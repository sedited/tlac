#define _GNU_SOURCE
#include "tlac.h"
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <pthread.h>
#include <stdatomic.h>
#include <unistd.h>
#include <signal.h>

static int NV, NT;
static V *states;
static uint32_t *parent;
static _Atomic uint64_t nstates;
static uint64_t lvl_lo, lvl_hi;
static _Atomic uint64_t next_ix;
static int done;
static volatile sig_atomic_t term;
static pthread_barrier_t bar;
static struct timespec t0;
static double last_progress;
#define NSHARD 2048u
#define CHUNK 32u
typedef struct { atomic_int lk; uint32_t *tab; uint64_t cap, cnt; } __attribute__((aligned(64))) shard_t;
static shard_t shards[NSHARD];
typedef struct { uint64_t gen; } __attribute__((aligned(64))) tstat_t;
static tstat_t *tstat;
static __thread int tid;
static __thread uint64_t head_ix;
static __thread uint64_t cur_succ;
static __thread int in_search;

#if defined(__x86_64__) || defined(__i386__)
#define CPU_RELAX() __builtin_ia32_pause()
#elif defined(__aarch64__)
#define CPU_RELAX() __asm__ __volatile__("yield")
#else
#define CPU_RELAX() ((void)0)
#endif

static inline void lock(atomic_int *l) {
  for (;;) {
    if (!atomic_exchange_explicit(l, 1, memory_order_acquire)) return;
    while (atomic_load_explicit(l, memory_order_relaxed)) CPU_RELAX();
  }
}
static inline void unlock(atomic_int *l) { atomic_store_explicit(l, 0, memory_order_release); }

static void *reserve(size_t bytes) {
  void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) { perror("mmap"); exit(75); }
  return p;
}

static uint64_t shash(const V *s) {
  uint64_t h = 0x84222325cbf29ce4ull;
  for (int i = 0; i < NV; i++) { h ^= s[i]; h *= 0x100000001b3ull; h ^= h >> 29; }
  h *= 0xff51afd7ed558ccdull;
  return h ^ (h >> 32);
}

static void shard_grow(shard_t *sh) {
  uint64_t ncap = sh->cap ? sh->cap * 2 : 1024;
  uint32_t *nt = calloc(ncap, sizeof(uint32_t));
  if (!nt) { perror("calloc"); exit(75); }
  for (uint64_t i = 0; i < sh->cap; i++) {
    uint32_t e = sh->tab[i];
    if (!e) continue;
    uint64_t j = shash(states + (uint64_t)(e - 1) * NV) & (ncap - 1);
    while (nt[j]) j = (j + 1) & (ncap - 1);
    nt[j] = e;
  }
  free(sh->tab);
  sh->tab = nt;
  sh->cap = ncap;
}

static int64_t insert(const V *s, uint32_t par, int *isnew) {
  uint64_t h = shash(s);
  shard_t *sh = &shards[(h >> 40) & (NSHARD - 1)];
  lock(&sh->lk);
  if ((sh->cnt + 1) * 2 > sh->cap) shard_grow(sh);
  uint64_t j = h & (sh->cap - 1);
  for (;;) {
    uint32_t e = sh->tab[j];
    if (!e) break;
    if (memcmp(states + (uint64_t)(e - 1) * NV, s, (size_t)NV * sizeof(V)) == 0) { unlock(&sh->lk); *isnew = 0; return e - 1; }
    j = (j + 1) & (sh->cap - 1);
  }
  uint64_t idx = atomic_fetch_add_explicit(&nstates, 1, memory_order_relaxed);
  if (idx >= 0xFFFFFFFEu) { unlock(&sh->lk); tl_fail(75, "state table full"); }
  memcpy(states + idx * NV, s, (size_t)NV * sizeof(V));
  parent[idx] = par;
  sh->tab[j] = (uint32_t)(idx + 1);
  sh->cnt++;
  unlock(&sh->lk);
  *isnew = 1;
  return (int64_t)idx;
}

static double elapsed(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)(t.tv_sec - t0.tv_sec) + (double)(t.tv_nsec - t0.tv_nsec) / 1e9;
}

static uint64_t total_gen(void) {
  uint64_t g = 0;
  for (int i = 0; i < NT; i++) g += tstat[i].gen;
  return g;
}

static uint64_t queued(void) {
  uint64_t n = atomic_load(&nstates), x = atomic_load(&next_ix);
  uint64_t lo = x < lvl_hi ? x : lvl_hi;
  return n > lo ? n - lo : 0;
}

static void print_state(int k, const V *s, int init) {
  printf("State %d:%s\n", k, init ? " <Initial predicate>" : "");
  for (int i = 0; i < NV; i++) {
    printf("/\\ %s = ", tl_spec.varnames[i]);
    tl_print(stdout, s[i]);
    printf("\n");
  }
  printf("\n");
}

static void print_trace(int64_t last, const V *extra) {
  uint64_t len = 0;
  for (int64_t i = last; i >= 0; i = parent[i] == 0xFFFFFFFFu ? -1 : (int64_t)parent[i]) len++;
  int64_t *chain = malloc(sizeof(int64_t) * (len + 1));
  uint64_t c = 0;
  for (int64_t i = last; i >= 0; i = parent[i] == 0xFFFFFFFFu ? -1 : (int64_t)parent[i]) chain[c++] = i;
  int k = 1;
  for (uint64_t i = c; i-- > 0;) { print_state(k, states + (uint64_t)chain[i] * NV, k == 1); k++; }
  if (extra) print_state(k, extra, 0);
  free(chain);
}

static void mem_stats(void) {
  tl_mem m;
  tl_mem_stats(&m);
  uint64_t ns = atomic_load(&nstates), vis = sizeof shards;
  for (uint32_t i = 0; i < NSHARD; i++) vis += shards[i].cap * 4;
  double d = ns ? (double)ns : 1.0;
  struct { const char *name; uint64_t b; } r[] = {
    {"value payload", m.payload}, {"value headers", m.headers}, {"heap chunk slack", m.heap - m.payload - m.headers},
    {"value offsets", m.off}, {"intern index", m.index}, {"retired intern tables", m.retired}, {"visited index", vis},
    {"states", ns * (uint64_t)NV * 4}, {"parents", ns * 4}, {"arenas last expansion", m.ta_cur}, {"arena peaks summed", m.ta_sum}, {"RSS", m.rss},
  };
  printf("Memory (MB, bytes per state):");
  for (size_t i = 0; i < sizeof r / sizeof r[0]; i++) printf("%s %s %llu %.1f", i ? "," : "", r[i].name, (unsigned long long)(r[i].b >> 20), (double)r[i].b / d);
  printf(", largest arena %llu MB\n", (unsigned long long)(m.ta_max >> 20));
  static const char *kn[] = {"bool", "int", "string", "set", "fcn", "lazy", "model value"};
  uint64_t tv = 0;
  printf("Interned values (count, per state):");
  for (int k = 0; k < 7; k++) { printf(" %s %llu %.3f,", kn[k], (unsigned long long)m.vals[k], (double)m.vals[k] / d); tv += m.vals[k]; }
  printf(" all %llu %.3f\n", (unsigned long long)tv, (double)tv / d);
}

static void stats_line(void) {
  printf("%llu states generated, %llu distinct states found, %llu states left on queue.\n",
         (unsigned long long)total_gen(), (unsigned long long)atomic_load(&nstates), (unsigned long long)queued());
  if (getenv("TLAC_MEMSTATS")) mem_stats();
}

static _Noreturn void finish(int code) {
  stats_line();
  double t = elapsed();
  printf("Finished in %.2fs (%.0f distinct states/s, %d threads)\n", t, t > 0 ? (double)atomic_load(&nstates) / t : 0.0, NT);
  fflush(stdout);
  _exit(code);
}

static void on_error(void) {
  static int busy;
  if (busy) return;
  busy = 1;
  if (in_search) {
    printf("The behavior up to this point is:\n");
    print_trace((int64_t)head_ix, NULL);
  }
  stats_line();
  fflush(stdout);
}

static _Noreturn void violated_inv(int k, int64_t idx, const V *extra) {
  tl_err_lock();
  printf("Error: Invariant %s is violated.\n", tl_spec.invnames[k]);
  print_trace(idx, extra);
  finish(12);
}

static _Noreturn void violated_act(int k, int64_t from, const V *to) {
  tl_err_lock();
  printf("Error: Action property %s is violated.\n", tl_spec.actnames[k]);
  print_trace(from, to);
  finish(13);
}

void tl_emit_init(V *s0) {
  tstat[tid].gen++;
  for (int i = 0; i < NV; i++) if (s0[i] == VNONE) tl_fail(75, "The initial state is not completely specified: %s", tl_spec.varnames[i]);
  V *s = s0;
  V tmp[256];
  if (tl_spec.nsym) { memcpy(tmp, s0, (size_t)NV * sizeof(V)); tl_spec.canon(tmp); s = tmp; }
  int isnew;
  insert(s, 0xFFFFFFFFu, &isnew);
  if (!isnew) return;
  int k = tl_spec.inv(s0);
  if (k >= 0) {
    tl_err_lock();
    printf("Error: Invariant %s is violated by the initial state:\n", tl_spec.invnames[k]);
    print_state(1, s0, 1);
    finish(12);
  }
  k = tl_spec.initprop(s0);
  if (k >= 0) {
    tl_err_lock();
    printf("Error: Property %s is violated by the initial state:\n", tl_spec.initnames[k]);
    print_state(1, s0, 1);
    finish(13);
  }
}

void tl_emit(V *s0, V *s1) {
  tstat[tid].gen++;
  cur_succ++;
  for (int i = 0; i < NV; i++) if (s1[i] == VNONE) tl_fail(75, "Successor state is not completely specified by the next-state action: %s", tl_spec.varnames[i]);
  V ps[256], tmp[256];
  for (int i = 0; i < NV; i++) ps[i] = tl_persist(s1[i]);
  V *s = ps;
  if (tl_spec.nsym) {
    int sv = tl_transient;
    tl_transient = 0;
    memcpy(tmp, ps, (size_t)NV * sizeof(V));
    tl_spec.canon(tmp);
    tl_transient = sv;
    s = tmp;
  }
  int isnew;
  insert(s, (uint32_t)head_ix, &isnew);
  uint64_t m = TL_MARK();
  if (isnew) {
    int k = tl_spec.inv(ps);
    if (k >= 0) violated_inv(k, (int64_t)head_ix, ps);
  }
  int k = tl_spec.act(s0, s1);
  if (k >= 0) violated_act(k, (int64_t)head_ix, s1);
  TL_REL0(m);
}

static void expand(uint64_t i) {
  V cur[256], s1[256];
  head_ix = i;
  tl_transient_begin();
  memcpy(cur, states + i * NV, (size_t)NV * sizeof(V));
  tl_unassigned(s1, NV);
  cur_succ = 0;
  tl_spec.next(cur, s1);
  if (cur_succ == 0 && tl_spec.deadlock) {
    tl_err_lock();
    printf("Error: Deadlock reached.\n");
    print_trace((int64_t)i, NULL);
    finish(11);
  }
}

static void *worker(void *arg) {
  tid = (int)(intptr_t)arg;
  tl_thread_init();
  in_search = 1;
  for (;;) {
    for (;;) {
      uint64_t c = atomic_fetch_add_explicit(&next_ix, CHUNK, memory_order_relaxed);
      if (c >= lvl_hi) break;
      tl_qs();
      uint64_t e = c + CHUNK < lvl_hi ? c + CHUNK : lvl_hi;
      for (uint64_t i = c; i < e; i++) expand(i);
      if (tid == 0) {
        if (term) { printf("Terminated.\n"); finish(143); }
        double t = elapsed();
        if (t - last_progress >= 60) {
          last_progress = t;
          printf("Progress: ");
          stats_line();
          fflush(stdout);
        }
      }
    }
    tl_offline();
    int r = pthread_barrier_wait(&bar);
    if (r == PTHREAD_BARRIER_SERIAL_THREAD) {
      lvl_lo = lvl_hi;
      lvl_hi = atomic_load(&nstates);
      atomic_store(&next_ix, lvl_lo);
      done = lvl_lo == lvl_hi;
    }
    pthread_barrier_wait(&bar);
    if (done) break;
  }
  return NULL;
}

static void on_term(int sig) { (void)sig; term = 1; }

int main(void) {
  clock_gettime(CLOCK_MONOTONIC, &t0);
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  const char *e = getenv("TLAC_THREADS");
  NT = e && atoi(e) > 0 ? atoi(e) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (NT < 1) NT = 1;
  tstat = calloc((size_t)NT, sizeof(tstat_t));
  tl_rt_init();
  NV = tl_spec.nvars;
  states = reserve((size_t)1 << 39);
  parent = reserve((size_t)1 << 34);
  tl_error_hook = on_error;
  tl_spec.consts();
  V s0[256];
  tl_unassigned(s0, NV);
  tl_spec.init(s0);
  printf("Finished computing initial states: %llu distinct states generated.\n", (unsigned long long)atomic_load(&nstates));
  lvl_lo = 0;
  lvl_hi = atomic_load(&nstates);
  atomic_store(&next_ix, 0);
  pthread_barrier_init(&bar, NULL, (unsigned)NT);
  if (getenv("TLAC_MEMSTATS")) signal(SIGTERM, on_term);
  pthread_t *th = calloc((size_t)NT, sizeof(pthread_t));
  for (int i = 1; i < NT; i++) pthread_create(&th[i], NULL, worker, (void *)(intptr_t)i);
  worker((void *)(intptr_t)0);
  for (int i = 1; i < NT; i++) pthread_join(th[i], NULL);
  printf("Model checking completed. No error has been found.\n");
  finish(0);
}
