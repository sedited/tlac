#define _GNU_SOURCE
#include "tlac.h"
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

static int NV;
static V *states;
static uint32_t *parent;
static uint64_t nstates, generated, head;
static uint32_t *vtab;
static uint64_t vcap;
static uint64_t cur_succ;
static struct timespec t0;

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

static void vgrow(void) {
  uint64_t ncap = vcap ? vcap * 2 : (1u << 20);
  uint32_t *nt = calloc(ncap, sizeof(uint32_t));
  if (!nt) { perror("calloc"); exit(75); }
  for (uint64_t i = 0; i < nstates; i++) {
    uint64_t j = shash(states + i * NV) & (ncap - 1);
    while (nt[j]) j = (j + 1) & (ncap - 1);
    nt[j] = (uint32_t)(i + 1);
  }
  free(vtab);
  vtab = nt;
  vcap = ncap;
}

static int64_t insert(const V *s, int *isnew) {
  if ((nstates + 1) * 2 > vcap) vgrow();
  uint64_t j = shash(s) & (vcap - 1);
  for (;;) {
    uint32_t e = vtab[j];
    if (!e) break;
    if (memcmp(states + (uint64_t)(e - 1) * NV, s, (size_t)NV * sizeof(V)) == 0) { *isnew = 0; return e - 1; }
    j = (j + 1) & (vcap - 1);
  }
  memcpy(states + nstates * NV, s, (size_t)NV * sizeof(V));
  vtab[j] = (uint32_t)(nstates + 1);
  *isnew = 1;
  return (int64_t)nstates++;
}

static double elapsed(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)(t.tv_sec - t0.tv_sec) + (double)(t.tv_nsec - t0.tv_nsec) / 1e9;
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

static void finish(int code) {
  printf("%llu states generated, %llu distinct states found, %llu states left on queue.\n",
         (unsigned long long)generated, (unsigned long long)nstates, (unsigned long long)(nstates - head));
  double t = elapsed();
  printf("Finished in %.2fs (%.0f distinct states/s)\n", t, t > 0 ? (double)nstates / t : 0.0);
  fflush(stdout);
  exit(code);
}

static int in_search;

static void on_error(void) {
  static int busy;
  if (busy) return;
  busy = 1;
  if (in_search) {
    printf("The behavior up to this point is:\n");
    print_trace((int64_t)head, NULL);
  }
  printf("%llu states generated, %llu distinct states found, %llu states left on queue.\n",
         (unsigned long long)generated, (unsigned long long)nstates, (unsigned long long)(nstates - head));
}

static void violated_inv(int k, int64_t idx, const V *extra) {
  printf("Error: Invariant %s is violated.\n", tl_spec.invnames[k]);
  print_trace(idx, extra);
  finish(12);
}

static void violated_act(int k, int64_t from, const V *to) {
  printf("Error: Action property %s is violated.\n", tl_spec.actnames[k]);
  print_trace(from, to);
  finish(13);
}

void tl_emit_init(V *s0) {
  generated++;
  for (int i = 0; i < NV; i++) if (s0[i] == VNONE) tl_fail(75, "The initial state is not completely specified: %s", tl_spec.varnames[i]);
  V *s = s0;
  V tmp[256];
  if (tl_spec.nsym) { memcpy(tmp, s0, (size_t)NV * sizeof(V)); tl_spec.canon(tmp); s = tmp; }
  int isnew;
  int64_t idx = insert(s, &isnew);
  if (!isnew) return;
  parent[idx] = 0xFFFFFFFFu;
  int k = tl_spec.inv(s0);
  if (k >= 0) {
    printf("Error: Invariant %s is violated by the initial state:\n", tl_spec.invnames[k]);
    print_state(1, s0, 1);
    finish(12);
  }
  k = tl_spec.initprop(s0);
  if (k >= 0) {
    printf("Error: Property %s is violated by the initial state:\n", tl_spec.initnames[k]);
    print_state(1, s0, 1);
    finish(13);
  }
}

void tl_emit(V *s0, V *s1) {
  generated++;
  cur_succ++;
  for (int i = 0; i < NV; i++) if (s1[i] == VNONE) tl_fail(75, "Successor state is not completely specified by the next-state action: %s", tl_spec.varnames[i]);
  V *s = s1;
  V tmp[256];
  if (tl_spec.nsym) { memcpy(tmp, s1, (size_t)NV * sizeof(V)); tl_spec.canon(tmp); s = tmp; }
  int isnew;
  int64_t idx = insert(s, &isnew);
  if (isnew) {
    parent[idx] = (uint32_t)head;
    int k = tl_spec.inv(s1);
    if (k >= 0) violated_inv(k, (int64_t)head, s1);
  }
  int k = tl_spec.act(s0, s1);
  if (k >= 0) violated_act(k, (int64_t)head, s1);
}

int main(void) {
  clock_gettime(CLOCK_MONOTONIC, &t0);
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  tl_rt_init();
  NV = tl_spec.nvars;
  states = reserve((size_t)1 << 39);
  parent = reserve((size_t)1 << 34);
  tl_error_hook = on_error;
  tl_spec.consts();
  V s0[256], s1[256], cur[256];
  tl_unassigned(s0, NV);
  tl_spec.init(s0);
  printf("Finished computing initial states: %llu distinct states generated.\n", (unsigned long long)nstates);
  double last = 0;
  in_search = 1;
  for (head = 0; head < nstates; head++) {
    memcpy(cur, states + head * NV, (size_t)NV * sizeof(V));
    tl_unassigned(s1, NV);
    cur_succ = 0;
    tl_spec.next(cur, s1);
    if (cur_succ == 0 && tl_spec.deadlock) {
      printf("Error: Deadlock reached.\n");
      print_trace((int64_t)head, NULL);
      finish(11);
    }
    if ((head & 0xffff) == 0) {
      double t = elapsed();
      if (t - last >= 60) {
        last = t;
        printf("Progress: %llu states generated, %llu distinct states found, %llu states left on queue.\n",
               (unsigned long long)generated, (unsigned long long)nstates, (unsigned long long)(nstates - head));
        fflush(stdout);
      }
    }
  }
  printf("Model checking completed. No error has been found.\n");
  finish(0);
}
