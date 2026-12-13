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
#include <errno.h>
#include <sys/wait.h>
#include <setjmp.h>
#include <fcntl.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif

#define NV (tl_spec.nvars)
#define NS (tl_spec.nslots)
#define NW (tl_spec.nwords)
#define LIVE (tl_spec.nlive > 0 || tl_spec.glive)
static int NT;
static uint32_t *states;
static uint32_t *parent;
static V *views;
static _Atomic uint64_t nalloc __attribute__((aligned(64)));
static uint64_t lvl_lo, lvl_hi;
static _Atomic uint64_t next_ix __attribute__((aligned(64)));
static int done;
static volatile sig_atomic_t term;
static pthread_barrier_t bar;
static struct timespec t0;
static double last_progress;
#define NSHARD 2048u
static uint64_t lvl_chunk;
typedef struct { uint64_t cap; _Atomic uint8_t *fp; _Atomic uint32_t tab[]; } vtab_t;
typedef struct { atomic_int lk; uint64_t cnt; } __attribute__((aligned(64))) shard_t;
static _Atomic(vtab_t *) vtabs[NSHARD];
static shard_t shards[NSHARD];
typedef struct { uint64_t gen, nnew; } __attribute__((aligned(64))) tstat_t;
static tstat_t *tstat;
static __thread int tid;
static __thread uint64_t ch_cur, ch_end;
static uint64_t CHUNK_IX;
#define HOLE 0xFFFFFFFEu
#define BK 64
#define RFLT_N 2048u
#define RFLT_M (RFLT_N - 1u)
#define RFLT4_N 1024u
#define RFLT4_M (RFLT4_N - 1u)
static int BATCH;
static __thread uint32_t *bw, *bpr, *bact, bn, vact, trunc_act;
static __thread uint64_t *bh;
static __thread uint32_t *rflt1;
static __thread uint64_t *rflt2;
static __thread uint32_t *rflt4;
static __thread uint64_t rflt_v[RFLT_N / 64u];
static __thread int rflt_on;
static __thread uint64_t head_ix;
static __thread uint64_t cur_succ;
static __thread int in_search, dsearch;
static __thread int no_trunc;
static __thread uint64_t trunc_ix = UINT64_MAX;
static int SW, ES, GB0, GSP, GAP;
static uint64_t ninit, *sbits, *eix;
typedef struct { uint32_t *p; uint64_t n, cap; } elog_t;
static elog_t *elogs;
static __thread uint64_t cur_rec;
static _Atomic uint64_t *ipend;
static __thread uint32_t *nsuc;
static __thread uint64_t nsn, nscap;
static __thread V *fbuf;
static __thread uint64_t fcap;
static jmp_buf ljb;
static int lreplay;
static void live_init(uint64_t ix, V *s);
static void npush(uint64_t j);
static int ALL_TYPED;
static int *untyped_ix;
static int n_untyped;
#define NONE 0xFFFFFFFFu
typedef struct { _Atomic uint64_t best; int64_t ref; } max_t;
static max_t *mx;
static int NMAX, mxdone;
static volatile sig_atomic_t bfsdone;
static atomic_int mxlk;
static FILE *ofp;
static pid_t opid;
static double orate;
static int odone;
static atomic_int halt;
static __thread int ocap;
static int DISK, dtl;
static uint64_t dshow, dqueue;
static __thread int dimm, dprobe;
static void dprint_trace(int64_t last, const V *extra);
static void dmax_print(void);
static void disk_emit(V *s0, V *s1, int chk);
static void ddead(void);
static void dfinish(void);
static __thread const uint64_t *rlate;
static __thread uint32_t rnlate;
static __thread unsigned char rseen[BK];
static int act_trunc(int64_t from, const V *to);
static __thread jmp_buf rjb;
static __thread uint8_t *dun;
static __thread uint64_t dunn, dk;
static const uint32_t *dreplay_prep(uint64_t p);
static const uint32_t *dread_state(uint64_t p);
static void dseg_event(void);
static void replay_emit(V *s0, V *s1, int chk);
static void ap_emit(V *s1, int chk);
static inline int cons_ph(V *s1);
static inline int acons_ph(V *s0, V *s1);

#if defined(TLAC_STATS) || defined(TLAC_DUMP_DOT)
__thread int tl_act_id = -1;
#endif

#ifdef TLAC_STATS
static void unpack(const uint32_t *w, V *s);
#define OBS_NSHARD 256u
typedef struct {
  uint32_t u;
  uint32_t v;
  int act_id;
} obs_edge_t;
typedef struct {
  atomic_int lk;
  uint32_t cap;
  uint32_t cnt;
  uint32_t kcap;
  uint8_t *fp;
  uint32_t *slot;
  V *keys;
} __attribute__((aligned(64))) obs_shard_t;
typedef struct {
  uint64_t *hits;
  uint64_t *edges;
  uint64_t *pairs;
  uint64_t *nondet;
  uint64_t *max_branch;
  uint64_t expanded;
  uint64_t total_edges;
  uint64_t max_out_degree;
  obs_edge_t *obs_edges;
  size_t obs_en;
  size_t obs_ecap;
} __attribute__((aligned(64))) act_tstat_t;
typedef struct {
  int act_id;
  uint64_t h;
  uint32_t w_off;
} st_edge_t;
static act_tstat_t *act_tstat;
static int obs_mode;
static int obs_n;
static int *obs_idx;
static obs_shard_t *obs_shards;
static __thread st_edge_t *st_ebuf;
static __thread uint32_t *st_wbuf;
static __thread size_t st_en, st_ecap;
static __thread const uint32_t *st_sort_w;
static __thread uint32_t st_sort_nw;
static __thread uint32_t *st_ovbuf;
static __thread size_t st_ovcap;

static inline void obs_lock(atomic_int *l) {
  for (;;) {
    if (!atomic_exchange_explicit(l, 1, memory_order_acquire)) return;
    while (atomic_load_explicit(l, memory_order_relaxed)) {
#if defined(__x86_64__) || defined(__i386__)
      __builtin_ia32_pause();
#elif defined(__aarch64__)
      __asm__ __volatile__("yield");
#endif
    }
  }
}

static inline void obs_unlock(atomic_int *l) {
  atomic_store_explicit(l, 0, memory_order_release);
}

static inline uint64_t obs_hash(const V *pv, int n) {
  uint64_t h = 0x84222325cbf29ce4ull;
  int i = 0;
  for (; i + 1 < n; i += 2) {
    uint64_t w = (uint64_t)pv[i] | ((uint64_t)pv[i + 1] << 32);
    h = (h ^ w) * 0x9e3779b97f4a7c15ull;
    h ^= h >> 31;
  }
  if (i < n) {
    h = (h ^ pv[i]) * 0x9e3779b97f4a7c15ull;
    h ^= h >> 31;
  }
  h ^= h >> 33;
  h *= 0xff51afd7ed558ccdull;
  h ^= h >> 33;
  h *= 0xc4ceb9fe1a85ec53ull;
  return h ^ (h >> 33);
}

static int obs_name_in_csv(const char *csv, const char *name) {
  size_t nlen = strlen(name);
  const char *p = csv;
  while (*p) {
    while (*p == ' ' || *p == '\t' || *p == ',') p++;
    if (!*p) break;
    const char *s = p;
    while (*p && *p != ',') p++;
    const char *e = p;
    while (e > s && (e[-1] == ' ' || e[-1] == '\t')) e--;
    if ((size_t)(e - s) == nlen && memcmp(s, name, nlen) == 0) return 1;
  }
  return 0;
}

static uint32_t obs_intern_slots(const V *s) {
  int sv = tl_transient;
  tl_transient = 0;
  V pv[obs_n];
  if (tl_spec.boxall) {
    V b[NV];
    tl_spec.boxall(s, b);
    for (int k = 0; k < obs_n; k++) pv[k] = tl_persist(v_norm(b[obs_idx[k]]));
  } else {
    for (int k = 0; k < obs_n; k++) pv[k] = tl_persist(v_norm(s[obs_idx[k]]));
  }
  tl_transient = sv;
  uint64_t h = obs_hash(pv, obs_n);
  uint32_t si = (uint32_t)((h >> 40) & (OBS_NSHARD - 1u));
  uint8_t f = (uint8_t)(0x80u | (h >> 57));
  obs_shard_t *sh = &obs_shards[si];
  obs_lock(&sh->lk);
  if (!sh->cap || (uint64_t)(sh->cnt + 1) * 5 > (uint64_t)sh->cap * 4) {
    uint32_t ncap = sh->cap ? sh->cap * 2 : 64u;
    uint8_t *nfp = calloc(ncap, 1);
    uint32_t *nslot = malloc((size_t)ncap * sizeof(uint32_t));
    if (!nfp || !nslot) { perror("malloc"); exit(75); }
    for (uint32_t i = 0; i < sh->cnt; i++) {
      uint64_t eh = obs_hash(sh->keys + (size_t)i * (size_t)obs_n, obs_n);
      uint8_t ef = (uint8_t)(0x80u | (eh >> 57));
      uint32_t j = (uint32_t)eh & (ncap - 1u);
      while (nfp[j]) j = (j + 1u) & (ncap - 1u);
      nfp[j] = ef;
      nslot[j] = i;
    }
    free(sh->fp);
    free(sh->slot);
    sh->fp = nfp;
    sh->slot = nslot;
    sh->cap = ncap;
  }
  uint32_t mask = sh->cap - 1u;
  uint32_t j = (uint32_t)h & mask;
  for (;;) {
    uint8_t x = sh->fp[j];
    if (!x) break;
    if (x == f) {
      uint32_t idx = sh->slot[j];
      if (memcmp(sh->keys + (size_t)idx * (size_t)obs_n, pv, (size_t)obs_n * sizeof(V)) == 0) {
        obs_unlock(&sh->lk);
        return (si << 24) | idx;
      }
    }
    j = (j + 1u) & mask;
  }
  if (sh->cnt >= (1u << 24)) { obs_unlock(&sh->lk); tl_fail(75, "obs state table full"); }
  if (sh->cnt == sh->kcap) {
    uint32_t nk = sh->kcap ? sh->kcap * 2 : 64u;
    sh->keys = realloc(sh->keys, (size_t)nk * (size_t)obs_n * sizeof(V));
    if (!sh->keys) { perror("realloc"); exit(75); }
    sh->kcap = nk;
  }
  uint32_t idx = sh->cnt++;
  memcpy(sh->keys + (size_t)idx * (size_t)obs_n, pv, (size_t)obs_n * sizeof(V));
  sh->slot[j] = idx;
  sh->fp[j] = f;
  obs_unlock(&sh->lk);
  return (si << 24) | idx;
}

static int obs_u32_qcmp(const void *pa, const void *pb) {
  uint32_t a = *(const uint32_t *)pa;
  uint32_t b = *(const uint32_t *)pb;
  return a < b ? -1 : a > b ? 1 : 0;
}

static int obs_edge_qcmp(const void *pa, const void *pb) {
  const obs_edge_t *a = (const obs_edge_t *)pa;
  const obs_edge_t *b = (const obs_edge_t *)pb;
  if (a->u != b->u) return a->u < b->u ? -1 : 1;
  if (a->act_id != b->act_id) return a->act_id < b->act_id ? -1 : 1;
  if (a->v != b->v) return a->v < b->v ? -1 : 1;
  return 0;
}

static void obs_push_edge(act_tstat_t *ts, uint32_t u, uint32_t v, int act_id) {
  if (ts->obs_en == ts->obs_ecap) {
    size_t nc = ts->obs_ecap ? ts->obs_ecap * 2 : 1024;
    ts->obs_edges = realloc(ts->obs_edges, nc * sizeof(obs_edge_t));
    if (!ts->obs_edges) { perror("realloc"); exit(75); }
    ts->obs_ecap = nc;
  }
  ts->obs_edges[ts->obs_en++] = (obs_edge_t){u, v, act_id};
}

static void act_stats_init(int nt) {
  int na = tl_spec.nactops;
  act_tstat = aligned_alloc(64, (size_t)nt * sizeof(act_tstat_t));
  if (!act_tstat) { perror("aligned_alloc"); exit(75); }
  memset(act_tstat, 0, (size_t)nt * sizeof(act_tstat_t));
  size_t n = na > 0 ? (size_t)na : 1;
  for (int i = 0; i < nt; i++) {
    act_tstat[i].hits = calloc(n, sizeof(uint64_t));
    act_tstat[i].edges = calloc(n, sizeof(uint64_t));
    act_tstat[i].pairs = calloc(n, sizeof(uint64_t));
    act_tstat[i].nondet = calloc(n, sizeof(uint64_t));
    act_tstat[i].max_branch = calloc(n, sizeof(uint64_t));
    if (!act_tstat[i].hits || !act_tstat[i].edges || !act_tstat[i].pairs ||
        !act_tstat[i].nondet || !act_tstat[i].max_branch) {
      perror("calloc"); exit(75);
    }
  }
  const char *oe = getenv("TLAC_OBS_VARS");
  if (oe && *oe && NV > 0) {
    obs_idx = malloc((size_t)NV * sizeof(int));
    if (!obs_idx) { perror("malloc"); exit(75); }
    obs_n = 0;
    for (int i = 0; i < NV; i++) {
      if (obs_name_in_csv(oe, tl_spec.varnames[i])) obs_idx[obs_n++] = i;
    }
    if (obs_n > 0 && obs_n < NV) {
      obs_mode = 1;
      obs_shards = aligned_alloc(64, OBS_NSHARD * sizeof(obs_shard_t));
      if (!obs_shards) { perror("aligned_alloc"); exit(75); }
      memset(obs_shards, 0, OBS_NSHARD * sizeof(obs_shard_t));
    } else {
      free(obs_idx);
      obs_idx = NULL;
      obs_n = 0;
      obs_mode = 0;
    }
  }
}

static inline void act_stats_begin(void) {
  tl_act_id = -1;
  st_en = 0;
}

static inline int st_edge_cmp_core(const st_edge_t *a, const st_edge_t *b, const uint32_t *wb, uint32_t nw) {
  if (a->act_id != b->act_id) return a->act_id < b->act_id ? -1 : 1;
  if (a->h != b->h) return a->h < b->h ? -1 : 1;
  if (nw) return memcmp(wb + a->w_off, wb + b->w_off, (size_t)nw * sizeof(uint32_t));
  return 0;
}

static int st_edge_qcmp(const void *pa, const void *pb) {
  return st_edge_cmp_core((const st_edge_t *)pa, (const st_edge_t *)pb, st_sort_w, st_sort_nw);
}

static void act_stats_record(int act_id, const uint32_t *w, uint64_t h) {
  uint32_t nw = (uint32_t)(NW ? NW : 1);
  if (st_en == st_ecap) {
    size_t nc = st_ecap ? st_ecap * 2 : 64;
    st_ebuf = realloc(st_ebuf, nc * sizeof(st_edge_t));
    st_wbuf = realloc(st_wbuf, nc * (size_t)nw * sizeof(uint32_t));
    if (!st_ebuf || !st_wbuf) { perror("realloc"); exit(75); }
    st_ecap = nc;
  }
  uint32_t woff = (uint32_t)(st_en * (size_t)nw);
  if (NW) memcpy(st_wbuf + woff, w, (size_t)NW * sizeof(uint32_t));
  else st_wbuf[woff] = 0;
  st_ebuf[st_en].act_id = act_id;
  st_ebuf[st_en].h = h;
  st_ebuf[st_en].w_off = woff;
  st_en++;
}

static void act_stats_end(int t, const V *cur) {
  act_tstat_t *ts = &act_tstat[t];
  ts->expanded++;
  size_t n = st_en;
  st_en = 0;
  if (n == 0) return;
  uint32_t nw = (uint32_t)NW;
  if (n <= 32) {
    for (size_t i = 1; i < n; i++) {
      st_edge_t cur_e = st_ebuf[i];
      size_t j = i;
      while (j > 0 && st_edge_cmp_core(&st_ebuf[j - 1], &cur_e, st_wbuf, nw) > 0) {
        st_ebuf[j] = st_ebuf[j - 1];
        j--;
      }
      st_ebuf[j] = cur_e;
    }
  } else {
    st_sort_w = st_wbuf;
    st_sort_nw = nw;
    qsort(st_ebuf, n, sizeof(st_edge_t), st_edge_qcmp);
  }
  int na = tl_spec.nactops;
  uint32_t obs_u = obs_mode ? obs_intern_slots(cur) : 0;
  uint64_t state_edges = 0;
  size_t i = 0;
  while (i < n) {
    int a = st_ebuf[i].act_id;
    size_t j = i + 1;
    uint64_t dist = 1;
    size_t ovn = 0;
    if (obs_mode && a >= 0 && a < na) {
      if (st_ovcap < 1) {
        st_ovcap = 64;
        st_ovbuf = realloc(st_ovbuf, st_ovcap * sizeof(uint32_t));
        if (!st_ovbuf) { perror("realloc"); exit(75); }
      }
      V us[NS];
      unpack(st_wbuf + st_ebuf[i].w_off, us);
      st_ovbuf[ovn++] = obs_intern_slots(us);
    }
    while (j < n && st_ebuf[j].act_id == a) {
      if (st_ebuf[j].h != st_ebuf[j - 1].h ||
          (nw && memcmp(st_wbuf + st_ebuf[j].w_off, st_wbuf + st_ebuf[j - 1].w_off, (size_t)nw * sizeof(uint32_t)) != 0)) {
        dist++;
        if (obs_mode && a >= 0 && a < na) {
          if (ovn == st_ovcap) {
            st_ovcap = st_ovcap ? st_ovcap * 2 : 64;
            st_ovbuf = realloc(st_ovbuf, st_ovcap * sizeof(uint32_t));
            if (!st_ovbuf) { perror("realloc"); exit(75); }
          }
          V us[NS];
          unpack(st_wbuf + st_ebuf[j].w_off, us);
          st_ovbuf[ovn++] = obs_intern_slots(us);
        }
      }
      j++;
    }
    uint64_t raw = (uint64_t)(j - i);
    if (a >= 0 && a < na) {
      ts->hits[a] += raw;
      ts->edges[a] += dist;
      ts->pairs[a] += 1;
      if (dist > 1) ts->nondet[a] += 1;
      if (dist > ts->max_branch[a]) ts->max_branch[a] = dist;
      if (obs_mode && ovn > 0) {
        if (ovn <= 32) {
          for (size_t p = 1; p < ovn; p++) {
            uint32_t cv = st_ovbuf[p];
            size_t q = p;
            while (q > 0 && st_ovbuf[q - 1] > cv) {
              st_ovbuf[q] = st_ovbuf[q - 1];
              q--;
            }
            st_ovbuf[q] = cv;
          }
        } else {
          qsort(st_ovbuf, ovn, sizeof(uint32_t), obs_u32_qcmp);
        }
        obs_push_edge(ts, obs_u, st_ovbuf[0], a);
        for (size_t p = 1; p < ovn; p++) {
          if (st_ovbuf[p] != st_ovbuf[p - 1]) obs_push_edge(ts, obs_u, st_ovbuf[p], a);
        }
      }
    }
    state_edges += dist;
    i = j;
  }
  ts->total_edges += state_edges;
  if (state_edges > ts->max_out_degree) ts->max_out_degree = state_edges;
}

static void act_stats_report(void) {
  if (!act_tstat) return;
  int na = tl_spec.nactops;
  if (na <= 0) return;
  uint64_t *hits = calloc((size_t)na, sizeof(uint64_t));
  uint64_t *edges = calloc((size_t)na, sizeof(uint64_t));
  uint64_t *pairs = calloc((size_t)na, sizeof(uint64_t));
  uint64_t *nondet = calloc((size_t)na, sizeof(uint64_t));
  uint64_t *maxb = calloc((size_t)na, sizeof(uint64_t));
  if (!hits || !edges || !pairs || !nondet || !maxb) { perror("calloc"); exit(75); }
  uint64_t expanded = 0, tot_out = 0, max_out = 0;
  for (int t = 0; t < NT; t++) {
    expanded += act_tstat[t].expanded;
    tot_out += act_tstat[t].total_edges;
    if (act_tstat[t].max_out_degree > max_out) max_out = act_tstat[t].max_out_degree;
    for (int a = 0; a < na; a++) {
      hits[a] += act_tstat[t].hits[a];
      edges[a] += act_tstat[t].edges[a];
      pairs[a] += act_tstat[t].pairs[a];
      nondet[a] += act_tstat[t].nondet[a];
      if (act_tstat[t].max_branch[a] > maxb[a]) maxb[a] = act_tstat[t].max_branch[a];
    }
  }
  uint64_t tot_edges = 0, tot_pairs = 0, tot_nondet = 0, gmaxb = 0;
  int ndead = 0;
  for (int a = 0; a < na; a++) {
    tot_edges += edges[a];
    tot_pairs += pairs[a];
    tot_nondet += nondet[a];
    if (maxb[a] > gmaxb) gmaxb = maxb[a];
    if (hits[a] == 0) ndead++;
  }
  uint64_t tot_det = tot_pairs - tot_nondet;
  double det_pct = tot_pairs ? 100.0 * (double)tot_det / (double)tot_pairs : 100.0;
  printf("Action coverage & permissiveness (%d actions, %llu states expanded, %llu edges, %llu pairs, %llu det_pairs, %.1f%% det, max_branch=%llu, max_out=%llu):\n",
         na, (unsigned long long)expanded, (unsigned long long)tot_edges,
         (unsigned long long)tot_pairs, (unsigned long long)tot_det, det_pct,
         (unsigned long long)gmaxb, (unsigned long long)max_out);
  for (int a = 0; a < na; a++) {
    const char *nm = (tl_spec.actopnames && tl_spec.actopnames[a]) ? tl_spec.actopnames[a] : "?";
    uint64_t dp = pairs[a] - nondet[a];
    double pct = pairs[a] ? 100.0 * (double)dp / (double)pairs[a] : 100.0;
    printf("  action %s: hits=%llu edges=%llu pairs=%llu nondet=%llu max_branch=%llu det=%.1f%%\n",
           nm, (unsigned long long)hits[a], (unsigned long long)edges[a],
           (unsigned long long)pairs[a], (unsigned long long)nondet[a],
           (unsigned long long)maxb[a], pct);
  }
  if (ndead == 0) {
    printf("Dead actions (0): none\n");
  } else {
    printf("Dead actions (%d):", ndead);
    for (int a = 0; a < na; a++) {
      if (hits[a] == 0) printf(" %s", (tl_spec.actopnames && tl_spec.actopnames[a]) ? tl_spec.actopnames[a] : "?");
    }
    printf("\n");
    if (bfsdone) {
      for (int a = 0; a < na; a++) {
        if (hits[a] == 0) {
          printf("Warning: dead action %s (0 hits)\n",
                 (tl_spec.actopnames && tl_spec.actopnames[a]) ? tl_spec.actopnames[a] : "?");
        }
      }
    }
  }
  if (obs_mode && bfsdone) {
    size_t tot_raw = 0;
    for (int t = 0; t < NT; t++) tot_raw += act_tstat[t].obs_en;
    uint64_t n_obs_states = 0;
    for (uint32_t si = 0; si < OBS_NSHARD; si++) n_obs_states += obs_shards[si].cnt;
    uint64_t *o_edges = calloc((size_t)na, sizeof(uint64_t));
    uint64_t *o_pairs = calloc((size_t)na, sizeof(uint64_t));
    uint64_t *o_nondet = calloc((size_t)na, sizeof(uint64_t));
    uint64_t *o_maxb = calloc((size_t)na, sizeof(uint64_t));
    if (!o_edges || !o_pairs || !o_nondet || !o_maxb) { perror("calloc"); exit(75); }
    if (tot_raw > 0) {
      obs_edge_t *all = malloc(tot_raw * sizeof(obs_edge_t));
      if (!all) { perror("malloc"); exit(75); }
      size_t pos = 0;
      for (int t = 0; t < NT; t++) {
        if (act_tstat[t].obs_en) {
          memcpy(all + pos, act_tstat[t].obs_edges, act_tstat[t].obs_en * sizeof(obs_edge_t));
          pos += act_tstat[t].obs_en;
        }
        free(act_tstat[t].obs_edges);
        act_tstat[t].obs_edges = NULL;
        act_tstat[t].obs_en = 0;
        act_tstat[t].obs_ecap = 0;
      }
      qsort(all, tot_raw, sizeof(obs_edge_t), obs_edge_qcmp);
      size_t idx = 0;
      while (idx < tot_raw) {
        uint32_t u = all[idx].u;
        int a = all[idx].act_id;
        size_t j = idx + 1;
        uint64_t dist = 1;
        while (j < tot_raw && all[j].u == u && all[j].act_id == a) {
          if (all[j].v != all[j - 1].v) dist++;
          j++;
        }
        if (a >= 0 && a < na) {
          o_edges[a] += dist;
          o_pairs[a] += 1;
          if (dist > 1) o_nondet[a] += 1;
          if (dist > o_maxb[a]) o_maxb[a] = dist;
        }
        idx = j;
      }
      free(all);
    }
    uint64_t ot_edges = 0, ot_pairs = 0, ot_nondet = 0, ogmaxb = 0;
    for (int a = 0; a < na; a++) {
      ot_edges += o_edges[a];
      ot_pairs += o_pairs[a];
      ot_nondet += o_nondet[a];
      if (o_maxb[a] > ogmaxb) ogmaxb = o_maxb[a];
    }
    uint64_t ot_det = ot_pairs - ot_nondet;
    double odet_pct = ot_pairs ? 100.0 * (double)ot_det / (double)ot_pairs : 100.0;
    printf("Projected obs permissiveness (%d/%d vars, %llu obs states, %llu edges, %llu pairs, %llu det_pairs, %.1f%% det, max_branch=%llu):\n",
           obs_n, NV, (unsigned long long)n_obs_states, (unsigned long long)ot_edges,
           (unsigned long long)ot_pairs, (unsigned long long)ot_det, odet_pct,
           (unsigned long long)ogmaxb);
    for (int a = 0; a < na; a++) {
      const char *nm = (tl_spec.actopnames && tl_spec.actopnames[a]) ? tl_spec.actopnames[a] : "?";
      uint64_t dp = o_pairs[a] - o_nondet[a];
      double pct = o_pairs[a] ? 100.0 * (double)dp / (double)o_pairs[a] : 100.0;
      printf("  obs_action %s: edges=%llu pairs=%llu nondet=%llu max_branch=%llu det=%.1f%%\n",
             nm, (unsigned long long)o_edges[a], (unsigned long long)o_pairs[a],
             (unsigned long long)o_nondet[a], (unsigned long long)o_maxb[a], pct);
    }
    free(o_edges); free(o_pairs); free(o_nondet); free(o_maxb);
    for (uint32_t si = 0; si < OBS_NSHARD; si++) {
      free(obs_shards[si].fp);
      free(obs_shards[si].slot);
      free(obs_shards[si].keys);
    }
    free(obs_shards);
    obs_shards = NULL;
    free(obs_idx);
    obs_idx = NULL;
  }
  free(hits); free(edges); free(pairs); free(nondet); free(maxb);
  (void)tot_out;
}
#endif

#ifdef TLAC_DUMP_DOT
static FILE *dot_fp;
static long dot_hdr;
static int dot_actlabels;
static int dot_err;
static pthread_mutex_t dot_mtx = PTHREAD_MUTEX_INITIALIZER;
static __thread FILE *dot_mem;
static __thread char *dot_mbuf;
static __thread size_t dot_mlen;

static void dot_unpack_wrap(const uint32_t *w, V *s);

static void dot_open(void) {
  const char *path = getenv("TLAC_DUMP_DOT");
  if (!path || !*path) return;
  const char *al = getenv("TLAC_DUMP_ACTIONLABELS");
  dot_actlabels = (al && *al && strcmp(al, "0") != 0) ? 1 : 0;
  dot_fp = fopen(path, "wb");
  if (!dot_fp) { perror("fopen"); exit(75); }
  setvbuf(dot_fp, NULL, _IOFBF, 1 << 18);
  fputs("strict digraph DiskGraph {\nnodesep=0.35;\nsubgraph cluster_graph {\ncolor=\"white\";\n", dot_fp);
  dot_hdr = ftell(dot_fp);
}

static void dot_thread_flush(int reopen);

static void dot_stop(int searched) {
  if (!dot_fp) return;
  if (searched) {
    dot_thread_flush(0);
    fputs("}\n}\n", dot_fp);
  }
  fflush(dot_fp);
  if (!searched && ftruncate(fileno(dot_fp), dot_hdr) != 0) dot_err = 1;
  fclose(dot_fp);
  dot_fp = NULL;
}

static void dot_thread_open(void) {
  if (!dot_fp) return;
  dot_mem = open_memstream(&dot_mbuf, &dot_mlen);
  if (!dot_mem) { perror("open_memstream"); exit(75); }
}

static void dot_thread_flush(int reopen) {
  if (!dot_mem) return;
  if (fclose(dot_mem) != 0) dot_err = 1;
  dot_mem = NULL;
  if (dot_mlen) {
    pthread_mutex_lock(&dot_mtx);
    if (fwrite(dot_mbuf, 1, dot_mlen, dot_fp) != dot_mlen) dot_err = 1;
    pthread_mutex_unlock(&dot_mtx);
  }
  free(dot_mbuf);
  dot_mbuf = NULL;
  dot_mlen = 0;
  if (reopen) {
    dot_mem = open_memstream(&dot_mbuf, &dot_mlen);
    if (!dot_mem) { perror("open_memstream"); exit(75); }
  }
}

static void dot_write_state_label(FILE *f, const uint32_t *w) {
  V u[NS ? NS : 1];
  V b[NV ? NV : 1];
  dot_unpack_wrap(w, u);
  const V *vals = u;
  if (tl_spec.boxall) {
    tl_spec.boxall(u, b);
    vals = b;
  }
  for (int i = 0; i < NV; i++) {
    if (i) fputs("\\n", f);
    if (NV == 1) fprintf(f, "%s = ", tl_spec.varnames[i]);
    else fprintf(f, "/\\\\ %s = ", tl_spec.varnames[i]);
    tl_print_dot(f, vals[i]);
  }
}

static void dot_emit_init(uint64_t idx, const uint32_t *w) {
  if (!dot_fp) return;
  uint64_t m = TL_MARK();
  fprintf(dot_fp, "%llu [label=\"", (unsigned long long)idx);
  dot_write_state_label(dot_fp, w);
  fputs("\",style = filled]\n", dot_fp);
  TL_REL0(m);
}

static void dot_emit_edge(uint64_t src, uint64_t dst, int isnew, const uint32_t *w, int aid) {
  if (!dot_fp) return;
  const char *an = "";
  if (dot_actlabels && aid >= 0 && aid < tl_spec.nactops && tl_spec.actopnames && tl_spec.actopnames[aid]) an = tl_spec.actopnames[aid];
  fprintf(dot_mem, "%llu -> %llu [label=\"%s\",color=\"black\",fontcolor=\"black\"];\n", (unsigned long long)src, (unsigned long long)dst, an);
  if (isnew) {
    uint64_t m = TL_MARK();
    fprintf(dot_mem, "%llu [label=\"", (unsigned long long)dst);
    dot_write_state_label(dot_mem, w);
    fputs("\"];\n", dot_mem);
    TL_REL0(m);
  }
  if (ftell(dot_mem) >= 131072) dot_thread_flush(1);
}

static void dot_close(int ok) {
  if (!dot_fp) return;
  if (ok) fputs("}\n}\n", dot_fp);
  if (ferror(dot_fp)) dot_err = 1;
  if (fclose(dot_fp) != 0) dot_err = 1;
  dot_fp = NULL;
  if (ok && dot_err) {
    fprintf(stderr, "Error: failed writing TLAC_DUMP_DOT output\n");
    _exit(75);
  }
}
#endif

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
#ifdef MADV_HUGEPAGE
  madvise(p, bytes, MADV_HUGEPAGE);
#endif
  return p;
}


static void elog_need(elog_t *l, uint64_t k) {
  if (l->n + k <= l->cap) return;
  uint64_t nc = l->cap ? l->cap * 2 : 1u << 16;
  while (nc < l->n + k) nc *= 2;
  uint32_t *np = realloc(l->p, nc * 4);
  if (!np) { perror("realloc"); exit(75); }
  l->p = np;
  l->cap = nc;
}

static inline int sbit(uint64_t v, int b) { return (int)((sbits[v * (uint64_t)SW + (uint64_t)(b >> 6)] >> (b & 63)) & 1u); }
static inline const uint32_t *adj(uint64_t v) { uint64_t x = eix[v]; return elogs[x >> 48].p + (x & 0xFFFFFFFFFFFFull); }

static inline uint64_t mix64(uint64_t k) {
  k ^= k >> 30;
  k *= 0xbf58476d1ce4e5b9ull;
  k ^= k >> 27;
  k *= 0x94d049bb133111ebull;
  return k ^ (k >> 31);
}

static inline uint64_t shash128(uint64_t a, uint64_t b) {
  uint64_t h = (a ^ 0x84222325cbf29ce4ull) * 0x9e3779b97f4a7c15ull;
  h = (h ^ b) * 0xff51afd7ed558ccdull;
  h ^= h >> 33;
  h *= 0xc4ceb9fe1a85ec53ull;
  return h ^ (h >> 33);
}

static inline uint64_t shash_nw(const uint32_t *s, int nw) {
  if (nw == 2) return mix64((uint64_t)s[0] | ((uint64_t)s[1] << 32));
  if (nw == 1) return mix64((uint64_t)s[0]);
  if (nw == 4) return shash128((uint64_t)s[0] | ((uint64_t)s[1] << 32), (uint64_t)s[2] | ((uint64_t)s[3] << 32));
  if (nw == 3) return shash128((uint64_t)s[0] | ((uint64_t)s[1] << 32), (uint64_t)s[2]);
  uint64_t h = 0x84222325cbf29ce4ull;
  int i = 0;
  for (; i + 1 < nw; i += 2) {
    uint64_t w = (uint64_t)s[i] | ((uint64_t)s[i + 1] << 32);
    h = (h ^ w) * 0x9e3779b97f4a7c15ull;
    h ^= h >> 31;
  }
  if (i < nw) {
    h = (h ^ s[i]) * 0x9e3779b97f4a7c15ull;
    h ^= h >> 31;
  }
  h ^= h >> 33;
  h *= 0xff51afd7ed558ccdull;
  h ^= h >> 33;
  h *= 0xc4ceb9fe1a85ec53ull;
  return h ^ (h >> 33);
}

static inline uint64_t shash(const uint32_t *s) { return shash_nw(s, NW); }


static inline uint64_t vtab_bytes(uint64_t cap) { return sizeof(vtab_t) + cap * (sizeof(uint32_t) + 1); }

static inline int st_eq_nw(const uint32_t *a, const uint32_t *b, int nw) {
  if (nw == 1) return a[0] == b[0];
  if (nw == 2) {
    uint64_t x, y;
    memcpy(&x, a, 8);
    memcpy(&y, b, 8);
    return x == y;
  }
  if (nw == 3) {
    uint64_t x, y;
    memcpy(&x, a, 8);
    memcpy(&y, b, 8);
    return x == y && a[2] == b[2];
  }
  if (nw == 4) {
    uint64_t x0, y0, x1, y1;
    memcpy(&x0, a, 8);
    memcpy(&y0, b, 8);
    memcpy(&x1, a + 2, 8);
    memcpy(&y1, b + 2, 8);
    return ((x0 ^ y0) | (x1 ^ y1)) == 0;
  }
  return memcmp(a, b, (size_t)nw * 4) == 0;
}

static inline int st_eq(const uint32_t *a, const uint32_t *b) { return st_eq_nw(a, b, NW); }

static void shard_grow(uint32_t si) {
  vtab_t *o = atomic_load_explicit(&vtabs[si], memory_order_relaxed);
  uint64_t ocap = o ? o->cap : 0;
  uint64_t ncap = ocap ? ocap * 2 : 128;
  vtab_t *n = calloc(1, vtab_bytes(ncap));
  if (!n) { perror("calloc"); exit(75); }
  n->cap = ncap;
  n->fp = (_Atomic uint8_t *)(n->tab + ncap);
  for (uint64_t i = 0; i < ocap; i++) {
    if (i + 8 < ocap && atomic_load_explicit(&o->fp[i + 8], memory_order_relaxed)) {
      uint32_t pe = atomic_load_explicit(&o->tab[i + 8], memory_order_relaxed);
      __builtin_prefetch(states + (uint64_t)(pe - 1) * NW);
    }
    uint8_t f = atomic_load_explicit(&o->fp[i], memory_order_relaxed);
    if (!f) continue;
    uint32_t e = atomic_load_explicit(&o->tab[i], memory_order_relaxed);
    uint64_t h = __builtin_expect(views != NULL, 0) ? mix64((uint64_t)views[e - 1]) : shash(states + (uint64_t)(e - 1) * NW), j = h & (ncap - 1);
    while (atomic_load_explicit(&n->fp[j], memory_order_relaxed)) j = (j + 1) & (ncap - 1);
    atomic_store_explicit(&n->tab[j], e, memory_order_relaxed);
    atomic_store_explicit(&n->fp[j], f, memory_order_relaxed);
  }
  atomic_store_explicit(&vtabs[si], n, memory_order_release);
  if (o) tl_retire(o, vtab_bytes(ocap));
}

static inline __attribute__((always_inline)) int64_t vprobe_nw(vtab_t *tb, const uint32_t *s, uint64_t h, uint64_t *slot, int nw) {
  uint64_t mask = tb->cap - 1, j = h & mask;
  uint8_t f = (uint8_t)(0x80u | (h >> 57));
  for (;;) {
    uint8_t x = atomic_load_explicit(&tb->fp[j], memory_order_acquire);
    if (!x) { *slot = j; return -1; }
    if (x == f) {
      uint32_t e = atomic_load_explicit(&tb->tab[j], memory_order_relaxed);
      if (st_eq_nw(states + (uint64_t)(e - 1) * (uint64_t)nw, s, nw)) return (int64_t)e - 1;
    }
    j = (j + 1) & mask;
  }
}

static inline int64_t vprobe(vtab_t *tb, const uint32_t *s, uint64_t h, uint64_t *slot) {
  return vprobe_nw(tb, s, h, slot, NW);
}

static void alloc_chunk(void) {
  ch_cur = atomic_fetch_add_explicit(&nalloc, CHUNK_IX, memory_order_relaxed);
  ch_end = ch_cur + CHUNK_IX;
  if (ch_end >= HOLE) tl_fail(75, "state table full");
  if (NW) {
    size_t step = 4096u / ((size_t)NW * 4u);
    if (!step) step = 1;
    for (uint64_t i = ch_cur; i < ch_end; i += step) states[i * (uint64_t)NW] = 0;
  }
  for (uint64_t i = ch_cur; i < ch_end; i += 1024u) parent[i] = 0;
  if (__builtin_expect(views != NULL, 0)) for (uint64_t i = ch_cur; i < ch_end; i += 1024u) views[i] = 0;
}

static inline __attribute__((always_inline)) int64_t insert_locked_nw(const uint32_t *s, uint64_t h, uint32_t par, vtab_t *old_tb, uint64_t old_slot, int *isnew, int nw) {
  uint8_t f = (uint8_t)(0x80u | (h >> 57));
  uint32_t si = (uint32_t)((h >> 40) & (NSHARD - 1));
  shard_t *sh = &shards[si];
  vtab_t *tb = atomic_load_explicit(&vtabs[si], memory_order_relaxed);
  if (!tb || (sh->cnt + 1) * 5 > tb->cap * 4) { shard_grow(si); tb = atomic_load_explicit(&vtabs[si], memory_order_relaxed); }
  uint64_t j;
  if (tb == old_tb && atomic_load_explicit(&tb->fp[old_slot], memory_order_relaxed) == 0) {
    j = old_slot;
  } else {
    int64_t r = vprobe_nw(tb, s, h, &j, nw);
    if (r >= 0) { *isnew = 0; return r; }
  }
  if (__builtin_expect(ch_cur == ch_end, 0)) alloc_chunk();
  uint64_t idx = ch_cur++;
  tstat[tid].nnew++;
  if (nw == 2) { memcpy(states + idx * 2, s, 8); }
  else if (nw == 4) memcpy(states + idx * 4, s, 16);
  else if (nw == 3) { memcpy(states + idx * 3, s, 8); states[idx * 3 + 2] = s[2]; }
  else if (nw == 1) states[idx] = s[0];
  else if (nw) memcpy(states + idx * (uint64_t)nw, s, (size_t)nw * 4);
  parent[idx] = par;
  atomic_store_explicit(&tb->tab[j], (uint32_t)(idx + 1), memory_order_relaxed);
  atomic_store_explicit(&tb->fp[j], f, memory_order_release);
  sh->cnt++;
  *isnew = 1;
  return (int64_t)idx;
}

static int64_t insert_locked(const uint32_t *s, uint64_t h, uint32_t par, vtab_t *old_tb, uint64_t old_slot, int *isnew) {
  return insert_locked_nw(s, h, par, old_tb, old_slot, isnew, NW);
}

static int64_t insert(const uint32_t *s, uint32_t par, int *isnew) {
  uint64_t h = shash(s);
  uint32_t k = (uint32_t)((h >> 40) & (NSHARD - 1));
  vtab_t *tb = atomic_load_explicit(&vtabs[k], memory_order_acquire);
  uint64_t slot = 0;
  if (tb) {
    int64_t r = vprobe(tb, s, h, &slot);
    if (r >= 0) { *isnew = 0; return r; }
  }
  lock(&shards[k].lk);
  int64_t r = insert_locked(s, h, par, tb, slot, isnew);
  unlock(&shards[k].lk);
  return r;
}

static int64_t vprobe_view(vtab_t *tb, V vw, uint64_t h, uint64_t *slot) {
  uint64_t mask = tb->cap - 1, j = h & mask;
  uint8_t f = (uint8_t)(0x80u | (h >> 57));
  for (;;) {
    uint8_t x = atomic_load_explicit(&tb->fp[j], memory_order_acquire);
    if (!x) { *slot = j; return -1; }
    if (x == f) {
      uint32_t e = atomic_load_explicit(&tb->tab[j], memory_order_relaxed);
      if (views[e - 1] == vw) return (int64_t)e - 1;
    }
    j = (j + 1) & mask;
  }
}

static int64_t insert_view(const uint32_t *s, V vw, uint32_t par, int *isnew) {
  uint64_t h = mix64((uint64_t)vw);
  uint8_t f = (uint8_t)(0x80u | (h >> 57));
  uint32_t si = (uint32_t)((h >> 40) & (NSHARD - 1));
  vtab_t *old_tb = atomic_load_explicit(&vtabs[si], memory_order_acquire);
  uint64_t old_slot = 0;
  if (old_tb) {
    int64_t r = vprobe_view(old_tb, vw, h, &old_slot);
    if (r >= 0) { *isnew = 0; return r; }
  }
  shard_t *sh = &shards[si];
  lock(&sh->lk);
  vtab_t *tb = atomic_load_explicit(&vtabs[si], memory_order_relaxed);
  if (!tb || (sh->cnt + 1) * 5 > tb->cap * 4) { shard_grow(si); tb = atomic_load_explicit(&vtabs[si], memory_order_relaxed); }
  uint64_t j;
  if (tb == old_tb && atomic_load_explicit(&tb->fp[old_slot], memory_order_relaxed) == 0) {
    j = old_slot;
  } else {
    int64_t r = vprobe_view(tb, vw, h, &j);
    if (r >= 0) { unlock(&sh->lk); *isnew = 0; return r; }
  }
  if (__builtin_expect(ch_cur == ch_end, 0)) alloc_chunk();
  uint64_t idx = ch_cur++;
  tstat[tid].nnew++;
  if (NW) memcpy(states + idx * (uint64_t)NW, s, (size_t)NW * 4);
  parent[idx] = par;
  views[idx] = vw;
  atomic_store_explicit(&tb->tab[j], (uint32_t)(idx + 1), memory_order_relaxed);
  atomic_store_explicit(&tb->fp[j], f, memory_order_release);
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

static uint64_t distinct(void) {
  if (DISK) return dshow;
  uint64_t n = 0;
  for (int i = 0; i < NT; i++) n += tstat[i].nnew;
  return n;
}

static uint64_t total_gen(void) {
  uint64_t g = 0;
  for (int i = 0; i < NT; i++) g += tstat[i].gen;
  return g;
}

static uint64_t queued(void) {
  if (DISK) return dqueue;
  uint64_t n = atomic_load(&nalloc), x = atomic_load(&next_ix);
  uint64_t lo = x < lvl_hi ? x : lvl_hi;
  return n > lo ? n - lo : 0;
}

#define PHC(p, st, e) ({ int _sp = tl_phase; const V *_ss = tl_phstate; tl_phase = (p); tl_phstate = (st); int _r = (e); tl_phase = _sp; tl_phstate = _ss; _r; })

static void print_vars(int k, const V *b, int init) {
  if (k) printf("State %d:%s\n", k, init ? " <Initial predicate>" : "");
  for (int i = 0; i < NV; i++) {
    printf(NV == 1 ? "%s = " : "/\\ %s = ", tl_spec.varnames[i]);
    tl_print(stdout, b[i]);
    printf("\n");
  }
  printf("\n");
}

static void print_state(int k, const V *s, int init) {
  if (!tl_spec.boxall) { print_vars(k, s, init); return; }
  V b[NV];
  tl_spec.boxall(s, b);
  print_vars(k, b, init);
}

static void unpack(const uint32_t *w, V *s) {
  if (tl_spec.unpack) tl_spec.unpack(w, s);
  else memcpy(s, w, (size_t)NW * 4);
}
#ifdef TLAC_DUMP_DOT
static void dot_unpack_wrap(const uint32_t *w, V *s) { unpack(w, s); }
#endif

static int pack(const V *s, uint32_t *w) {
#if defined(TLAC_LAZY_FCN) && defined(TLAC_ASSERT_LAZY)
  for (int i = 0; i < NS; i++) {
    if (s[i] != VNONE && s[i] != VOOT && (!tl_spec.typed || !tl_spec.typed[i])) {
      if ((s[i] & VT) || tl_v_has_lazy(s[i])) { fprintf(stderr, "TLAC_ASSERT_LAZY: pack lazy slot %d\n", i); abort(); }
    }
  }
#endif
  if (tl_spec.pack) return tl_spec.pack(s, w);
  memcpy(w, s, (size_t)NW * 4);
  return 1;
}

static void print_packed(int k, const uint32_t *w, int init) {
  V s[NS];
  unpack(w, s);
  print_state(k, s, init);
}


static void ovals(const V *b) {
  for (int i = 0; i < NV; i++) { fputc('\t', ofp); tl_oprint(ofp, b[i]); }
}

static void oslots(const V *s) {
  if (!tl_spec.boxall) { ovals(s); return; }
  V b[NV];
  tl_spec.boxall(s, b);
  ovals(b);
}

static void opacked(const uint32_t *w) {
  V s[NS];
  unpack(w, s);
  oslots(s);
}

static void oemit(V *s1) {
  V ps[NS], tmp[NS], u[NS];
  uint32_t w[NW ? NW : 1];
  const unsigned char *ty = tl_spec.typed;
  for (int i = 0; i < NS; i++) ps[i] = ALL_TYPED || (ty && (ty[i] || s1[i] == VOOT)) ? s1[i] : tl_persist(s1[i]);
  int ok = tl_spec.canon_pack ? tl_spec.canon_pack(ps, w) : pack(ps, w);
  if (ok && tl_spec.nsym && !tl_spec.canon_pack) {
    int sv = tl_transient;
    tl_transient = 0;
    memcpy(tmp, ps, (size_t)NS * sizeof(V));
    tl_spec.canon(tmp);
    tl_transient = sv;
    pack(tmp, w);
  }
  fputc('N', ofp);
  if (ok) { unpack(w, u); oslots(u); } else oslots(s1);
  fputc('\n', ofp);
}

static void oracle_start(void) {
  const char *n = getenv("TLAC_ORACLE"), *cmd = getenv("TLAC_ORACLE_CMD");
  if (!n || !*n) return;
  orate = atof(n);
  if (!cmd) { fprintf(stderr, "TLAC_ORACLE needs TLAC_ORACLE_CMD (set by tlac.sh)\n"); exit(2); }
  int fd[2];
  if (pipe(fd)) { perror("pipe"); exit(75); }
  size_t cl = strlen(cmd) + 6;
  char *ec = malloc(cl);
  if (!ec) { perror("malloc"); exit(75); }
  snprintf(ec, cl, "exec %s", cmd);
  signal(SIGCHLD, SIG_DFL);
  fflush(stdout);
  pid_t me = getpid();
  opid = fork();
  if (opid < 0) { perror("fork"); exit(75); }
  if (opid == 0) {
#ifdef __linux__
    prctl(PR_SET_PDEATHSIG, SIGKILL);
#endif
    if (getppid() != me) _exit(75);
    dup2(fd[0], 0);
    close(fd[0]);
    close(fd[1]);
    execl("/bin/sh", "sh", "-c", ec, (char *)NULL);
    _exit(127);
  }
  free(ec);
  close(fd[0]);
  signal(SIGPIPE, SIG_IGN);
  ofp = fdopen(fd[1], "w");
  setvbuf(ofp, NULL, _IOFBF, 1 << 16);
  fputc('H', ofp);
  for (int i = 0; i < NV; i++) fprintf(ofp, "\t%s", tl_spec.varnames[i]);
  fputc('\n', ofp);
}

static void oracle_end(void) {
  if (!ofp || odone) return;
  odone = 1;
  if (ninit && ninit <= 100000) {
    for (uint64_t i = 0; i < ninit; i++) if (parent[i] != HOLE) { fputc('I', ofp); opacked(states + i * NW); fputc('\n', ofp); }
    fputs("IE\n", ofp);
  }
  uint64_t lo = lvl_lo, cnt = 0;
  for (uint64_t i = 0; i < lo; i++) cnt += parent[i] != HOLE;
  double p = cnt ? orate / (double)cnt : 0;
  uint64_t r = (uint64_t)time(NULL) ^ ((uint64_t)getpid() << 32) ^ 0x9e3779b97f4a7c15ull;
  for (uint64_t i = 0; i < lo; i++) {
    if (parent[i] == HOLE) continue;
    r = mix64(r + 0x9e3779b97f4a7c15ull);
    if ((double)(r >> 11) * 0x1.0p-53 >= p) continue;
    V cur[2 * NS], s1[2 * NS];
    unpack(states + i * NW, cur);
    fputc('S', ofp);
    oslots(cur);
    fputc('\n', ofp);
    tl_transient_begin();
    memset(s1, 0xFF, (size_t)(2 * NS) * sizeof(V));
    ocap = 1;
    tl_spec.next(cur, s1);
    ocap = 0;
    fputs(".\n", ofp);
  }
  fflush(stdout);
  fclose(ofp);
  int st = 0;
  while (waitpid(opid, &st, 0) < 0 && errno == EINTR) {}
  if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
    if (!WIFEXITED(st) || WEXITSTATUS(st) != 7) printf("Error: oracle failed (status %d)\n", st);
    fflush(stdout);
    _exit(7);
  }
}

static void print_trace(int64_t last, const V *extra) {
  if (DISK) { dprint_trace(last, extra); return; }
  uint64_t len = 0;
  for (int64_t i = last; i >= 0; i = parent[i] == 0xFFFFFFFFu ? -1 : (int64_t)parent[i]) len++;
  int64_t *chain = malloc(sizeof(int64_t) * (len + 1));
  uint64_t c = 0;
  for (int64_t i = last; i >= 0; i = parent[i] == 0xFFFFFFFFu ? -1 : (int64_t)parent[i]) chain[c++] = i;
  int k = 1;
  for (uint64_t i = c; i-- > 0;) { print_packed(k, states + (uint64_t)chain[i] * NW, k == 1); k++; }
  if (extra) print_state(k, extra, 0);
  free(chain);
}

static void mem_stats(void) {
  tl_mem m;
  tl_mem_stats(&m);
  uint64_t ns = distinct(), na = atomic_load(&nalloc), vis = sizeof shards + sizeof vtabs;
  for (uint32_t i = 0; i < NSHARD; i++) {
    vtab_t *t = atomic_load(&vtabs[i]); if (t) vis += vtab_bytes(t->cap);
  }
  double d = ns ? (double)ns : 1.0;
  struct { const char *name; uint64_t b; } r[] = {
    {"value payload", m.payload}, {"value headers", m.headers}, {"heap chunk slack", m.heap - m.payload - m.headers - m.tails}, {"slab chunk tails", m.tails},
    {"value offsets", m.off}, {"intern index", m.index}, {"retired intern tables", m.retired}, {"visited index", vis},
    {"states", na * (uint64_t)NW * 4}, {"parents", na * 4}, {"arenas last expansion", m.ta_cur},
    {"arena peaks summed", m.ta_sum}, {"RSS", m.rss},
  };
  printf("Memory (MB, bytes per state):");
  for (size_t i = 0; i < sizeof r / sizeof r[0]; i++) printf("%s %s %llu %.1f", i ? "," : "", r[i].name, (unsigned long long)(r[i].b >> 20), (double)r[i].b / d);
  printf(", largest arena %llu MB\n", (unsigned long long)(m.ta_max >> 20));
  static const char *kn[] = {"bool", "int", "string", "set", "fcn", "lazy", "model value"};
  uint64_t tv = 0;
  printf("Interned values (count, per state):");
  for (int k = 0; k < 7; k++) { printf(" %s %llu %.3f,", kn[k], (unsigned long long)m.vals[k], (double)m.vals[k] / d); tv += m.vals[k]; }
  printf(" all %llu %.3f, records in slabs %llu, record shapes %llu\n", (unsigned long long)tv, (double)tv / d, (unsigned long long)m.slab, (unsigned long long)m.shapes);
}

static void stats_line(void) {
  printf(tl_msgs[TL_MSG_STATS],
         (unsigned long long)total_gen(), (unsigned long long)distinct(), (unsigned long long)queued());
  if (getenv("TLAC_MEMSTATS")) mem_stats();
}

static void max_eval(const V *s, int64_t ix) {
  int64_t r[NMAX];
  tl_spec.maxv((V *)s, r);
  for (int k = 0; k < NMAX; k++) {
    uint64_t p = ((uint64_t)((uint32_t)r[k] ^ 0x80000000u) << 32) | (uint32_t)~(uint64_t)ix;
    if (p <= atomic_load_explicit(&mx[k].best, memory_order_relaxed)) continue;
    lock(&mxlk);
    if (p > atomic_load_explicit(&mx[k].best, memory_order_relaxed)) {
      mx[k].ref = ix;
      atomic_store_explicit(&mx[k].best, p, memory_order_relaxed);
    }
    unlock(&mxlk);
  }
}

static void max_print(void) {
  if (mxdone) return;
  mxdone = 1;
  if (DISK) { dmax_print(); return; }
  lock(&mxlk);
  for (int k = 0; k < NMAX; k++) {
    uint64_t b = atomic_load(&mx[k].best);
    if (!b) continue;
    printf("Maximum of %s: %d%s\n", tl_spec.maxnames[k], (int32_t)((uint32_t)(b >> 32) ^ 0x80000000u), bfsdone ? "" : " (lower bound)");
    print_trace(mx[k].ref, NULL);
  }
  unlock(&mxlk);
}

static _Noreturn void finish(int code) {
  atomic_store(&halt, 1);
#ifdef TLAC_DUMP_DOT
  dot_stop(in_search);
#endif
  if (code != 143) oracle_end();
  else if (opid > 0) kill(opid, SIGKILL);
  if (NMAX) max_print();
  stats_line();
#ifdef TLAC_COUNT
  tl_cnt_report(distinct());
#endif
#ifdef TLAC_STATS
  act_stats_report();
#endif
  double t = elapsed();
  if (DISK) dfinish();
  printf("Finished in %.2fs (%.0f distinct states/s, %d threads)\n", t, t > 0 ? (double)distinct() / t : 0.0, NT);
  fflush(stdout);
  _exit(code);
}

static void replay_nested(int code) { if (ocap == 3) longjmp(rjb, code == 255 ? 255 : code == 14 ? 14 : 75); }

static void replay_emit(V *s0, V *s1, int chk) {
  tstat[tid].gen++;
  uint64_t rk = cur_succ++;
  if (chk) for (int i = 0; i < NS; i++) if (s1[i] == VNONE) longjmp(rjb, 75);
  int unseen = 1;
  V psb[NS], tmp[NS];
  V *ps = s1;
  if (!ALL_TYPED) {
    ps = psb;
    if (tl_spec.typed) {
      memcpy(psb, s1, (size_t)NS * sizeof(V));
      for (int k = 0; k < n_untyped; k++) { int i = untyped_ix[k]; if (psb[i] != VOOT) psb[i] = tl_persist(psb[i]); }
    } else {
      for (int i = 0; i < NS; i++) psb[i] = tl_persist(s1[i]);
    }
  }
  if (!tl_spec.cons || (cons_ph(s1) && acons_ph(s0, s1))) {
    uint32_t w[NW];
    if (tl_spec.canon_pack) { if (!tl_spec.canon_pack(ps, w)) longjmp(rjb, 1); }
    else {
      if ((!tl_spec.nsym || tl_spec.pack) && !pack(ps, w)) longjmp(rjb, 1);
      if (tl_spec.nsym) { memcpy(tmp, ps, (size_t)NS * sizeof(V)); tl_spec.canon(tmp); pack(tmp, w); }
    }
    if (DISK) { unseen = rk >= dunn || dun[rk]; if (unseen && rk > dk) dshow++; }
    else {
      int isnew;
      int64_t idx;
      if (tl_spec.view) {
        uint64_t vm = TL_MARK();
        V vw = tl_persist(v_norm(tl_spec.view(ps)));
        TL_REL0(vm);
        idx = insert_view(w, vw, (uint32_t)head_ix, &isnew);
      } else {
        idx = insert(w, (uint32_t)head_ix, &isnew);
      }
      unseen = isnew;
      for (uint32_t i = 0; i < rnlate && !unseen; i++)
        if (rlate[i] == (uint64_t)idx && !rseen[i]) { rseen[i] = 1; tstat[tid].nnew++; unseen = 1; }
    }
  }
  if (unseen && tl_spec.ninv && PHC(PH_INV, ps, tl_spec.inv(ps)) >= 0) longjmp(rjb, 1);
  if (tl_spec.nact && PHC(PH_ACT, s1, tl_spec.act(s0, s1)) >= 0) longjmp(rjb, 1);
}

static void inv_replay(void) {
  V cur[2 * NS], s1[2 * NS];
  uint64_t p = head_ix;
  const uint32_t *pw = DISK ? dreplay_prep(p) : states + p * NW;
  if (!DISK && rnlate) { tstat[tid].nnew -= rnlate; memset(rseen, 0, rnlate); }
  int sv = ocap;
  ocap = 3;
  tl_nested_hook = replay_nested;
  int r = setjmp(rjb);
#ifdef TLAC_LAZY_FCN
  if (r != 0) tl_keep_lazy = 0;
#endif
  if (r == 0) {
    tl_transient_begin();
    unpack(pw, cur);
    cur_succ = 0;
    memset(s1, 0xFF, (size_t)(2 * NS) * sizeof(V));
    tl_phase = PH_NEXT;
    tl_spec.next(cur, s1);
  }
  tl_nested_hook = NULL;
  ocap = sv;
  tl_phase = PH_INV;
  if (r > 1) tl_exit_override = r;
}

static void on_error(void) {
  static int busy;
  if (busy) return;
  busy = 1;
  atomic_store(&halt, 1);
  int act_tr = 0;
  if (in_search && tl_phase == PH_ACT) act_tr = act_trunc((int64_t)head_ix, tl_phstate);
  if (in_search && tl_phase != PH_LIVE && tl_phase != PH_ACONS) {
    printf("%s", tl_msgs[TL_MSG_BEHAVIOR]);
    print_trace((int64_t)head_ix, (tl_phase == PH_INV || tl_phase == PH_INCOMP || (tl_phase == PH_ACT && !act_tr)) ? tl_phstate : NULL);
  }
  if (in_search && tl_phase == PH_INV) inv_replay();
  if (act_tr) tl_exit_override = act_tr;
  stats_line();
  fflush(stdout);
  if (ofp && !odone && !tl_oskip && (in_search || !bfsdone)) {
    fputc('E', ofp);
    if (in_search) opacked(states + head_ix * NW);
    fputc('\n', ofp);
  }
  oracle_end();
}

static _Noreturn void violated_inv(int k, int64_t idx, const V *extra) {
  tl_err_lock();
  int tr = ((uint64_t)idx == trunc_ix && vact == trunc_act) || (!BATCH && !DISK && extra && idx >= 0 && act_trunc(idx, extra));
  printf(tl_msgs[TL_MSG_INV_VIOL], tl_spec.invnames[k]);
  printf("%s", tl_msgs[TL_MSG_BEHAVIOR]);
  print_trace(idx, tr ? NULL : extra);
  if (ofp && !odone) { fprintf(ofp, "V\t%d", k); oslots(extra); fputc('\n', ofp); }
  finish(12);
}

static __thread V *ap_want;
static __thread uint32_t ap_match_act;

static void ap_nested(int code) {
  int c = code == 255 ? 255 : code == 14 ? 14 : 75;
  longjmp(rjb, ap_match_act && ap_match_act < tl_actseq ? 2 : c);
}

static void ap_emit(V *s1, int chk) {
  if (chk) for (int i = 0; i < NS; i++) if (s1[i] == VNONE) return;
  if (ap_match_act && ap_match_act < tl_actseq) longjmp(rjb, 2);
  V b[NV];
  if (tl_spec.boxall) tl_spec.boxall(s1, b);
  else memcpy(b, s1, (size_t)NV * sizeof(V));
  for (int i = 0; i < NV; i++) if (tl_persist(v_norm(b[i])) != ap_want[i]) return;
  if (!ap_match_act) ap_match_act = tl_actseq;
}

static int act_trunc(int64_t from, const V *to) {
  V want[NV], cur[2 * NS], s1[2 * NS];
  if (tl_spec.boxall) tl_spec.boxall(to, want);
  else memcpy(want, to, (size_t)NV * sizeof(V));
  for (int i = 0; i < NV; i++) want[i] = tl_persist(v_norm(want[i]));
  const uint32_t *pw = DISK ? dread_state((uint64_t)from) : states + (uint64_t)from * NW;
  uint64_t m = TL_MARK();
  int sv_ocap = ocap, sv_ph = tl_phase;
  void (*sv_nh)(int) = tl_nested_hook;
  void (*sv_fh)(void) = tl_flush_hook;
  uint32_t sv_aseq = tl_actseq;
  ap_want = want;
  ap_match_act = 0;
  ocap = 4;
  tl_nested_hook = ap_nested;
  tl_flush_hook = NULL;
  int r = setjmp(rjb);
#ifdef TLAC_LAZY_FCN
  if (r != 0) tl_keep_lazy = 0;
#endif
  if (r == 0) {
    unpack(pw, cur);
    memset(s1, 0xFF, (size_t)(2 * NS) * sizeof(V));
    tl_actseq = 0;
    tl_ep_reset();
    tl_phase = PH_NEXT;
    tl_spec.next(cur, s1);
  }
  tl_nested_hook = sv_nh;
  tl_flush_hook = sv_fh;
  ocap = sv_ocap;
  tl_phase = sv_ph;
  tl_actseq = sv_aseq;
  ap_want = NULL;
  TL_REL0(m);
  return r == 2 ? 0 : r;
}

static _Noreturn void violated_act(int k, int64_t from, const V *to) {
  tl_err_lock();
  int tr = act_trunc(from, to);
  printf(tl_msgs[TL_MSG_ACT_VIOL], tl_spec.actnames[k]);
  printf("%s", tl_msgs[TL_MSG_BEHAVIOR]);
  print_trace(from, tr ? NULL : to);
  if (ofp && !odone) { fprintf(ofp, "A\t%d", k); opacked(states + (uint64_t)from * NW); oslots(to); fputc('\n', ofp); }
  finish(13);
}

static inline uint64_t calc_chunk(uint64_t n) {
  uint64_t c = n / ((uint64_t)NT * 4u);
  if (c < 1u) c = 1u;
  if (c > 256u) c = 256u;
  return c;
}

static void eflush(int trunc);

static _Noreturn void outside(const V *s, int init) {
  if (!init) eflush(0);
  V b[NV];
  tl_spec.boxall(s, b);
  int k = tl_spec.invb(b);
  if (k < 0) tl_fail(75, "a state outside the types derived from the invariants satisfies the invariants");
  tl_err_lock();
  tstat[tid].nnew++;
  dshow += DISK;
  if (ofp && !odone) { fprintf(ofp, "V\t%d", k); ovals(b); fputc('\n', ofp); }
  if (init) {
    printf(tl_msgs[TL_MSG_INV_INIT], tl_spec.invnames[k]);
    print_vars(0, b, 1);
    finish(12);
  }
  printf(tl_msgs[TL_MSG_INV_VIOL], tl_spec.invnames[k]);
  printf("%s", tl_msgs[TL_MSG_BEHAVIOR]);
  print_trace((int64_t)head_ix, NULL);
  uint64_t len = DISK ? (uint64_t)dtl + 1 : 0;
  if (!DISK) for (int64_t i = (int64_t)head_ix; i >= 0; i = parent[i] == 0xFFFFFFFFu ? -1 : (int64_t)parent[i]) len++;
  print_vars((int)len + 1, b, 0);
  finish(12);
}

static __attribute__((noinline)) void bflush_invc(const uint64_t *nw_ix, const uint32_t *nact, uint32_t nn, int nw) {
  uint64_t hx = head_ix;
  for (uint32_t i = 0; i < nn; i++) {
    V st[2 * NS], pst[2 * NS];
    uint64_t ix = nw_ix[i];
    uint32_t par = parent[ix];
    unpack(states + ix * (uint64_t)nw, st);
    head_ix = par;
    rlate = nw_ix + i + 1;
    rnlate = nn - 1 - i;
    uint64_t m = TL_MARK();
    int k;
    if (par != 0xFFFFFFFFu && (!tl_spec.nsym || parent[par] != 0xFFFFFFFFu)) {
      unpack(states + (uint64_t)par * (uint64_t)nw, pst);
      k = PHC(PH_INV, st, tl_spec.invc(st, pst));
    } else {
      k = PHC(PH_INV, st, tl_spec.inv(st));
    }
    if (k >= 0) { tstat[tid].nnew -= nn - 1 - i; vact = nact[i]; violated_inv(k, (int64_t)par, st); }
    if (NMAX) max_eval(st, (int64_t)ix);
    TL_REL0(m);
  }
  head_ix = hx;
}

static inline __attribute__((always_inline)) void bflush_nw(int nw) {
  uint32_t n = bn;
  if (!n) return;
  bn = 0;
  vtab_t *tb[BK];
  for (uint32_t i = 0; i < n; i++) {
    uint64_t h = bh[i];
    tb[i] = atomic_load_explicit(&vtabs[(h >> 40) & (NSHARD - 1)], memory_order_acquire);
    if (tb[i]) {
      uint64_t j = h & (tb[i]->cap - 1);
      __builtin_prefetch((const void *)&tb[i]->fp[j]);
      __builtin_prefetch((const void *)&tb[i]->tab[j]);
    }
  }
  for (uint32_t i = 0; i < n; i++) {
    if (!tb[i]) continue;
    uint64_t h = bh[i], j = h & (tb[i]->cap - 1);
    if (atomic_load_explicit(&tb[i]->fp[j], memory_order_relaxed) == (uint8_t)(0x80u | (h >> 57)))
      __builtin_prefetch(states + (uint64_t)(atomic_load_explicit(&tb[i]->tab[j], memory_order_relaxed) - 1) * (uint64_t)nw);
  }
  uint64_t nw_ix[BK];
  uint32_t nact[BK], nn = 0;
  for (uint32_t i = 0; i < n; i++) {
    const uint32_t *w = bw + (size_t)i * (size_t)nw;
    uint64_t h = bh[i], slot = 0;
    if (tb[i] && vprobe_nw(tb[i], w, h, &slot, nw) >= 0) continue;
    if (__builtin_expect(ch_cur == ch_end, 0)) alloc_chunk();
    atomic_int *lk = &shards[(h >> 40) & (NSHARD - 1)].lk;
    int isnew;
    lock(lk);
    int64_t r = insert_locked_nw(w, h, bpr[i], tb[i], slot, &isnew, nw);
    unlock(lk);
    if (isnew) { nact[nn] = bact[i]; nw_ix[nn++] = (uint64_t)r; }
  }
  if (!nn || !(tl_spec.ninv || NMAX)) return;
  if (tl_spec.invc) { bflush_invc(nw_ix, nact, nn, nw); return; }
  uint64_t hx = head_ix;
  for (uint32_t i = 0; i < nn; i++) {
    V st[2 * NS];
    uint64_t ix = nw_ix[i];
    unpack(states + ix * (uint64_t)nw, st);
    head_ix = parent[ix];
    rlate = nw_ix + i + 1;
    rnlate = nn - 1 - i;
    uint64_t m = TL_MARK();
    int k = PHC(PH_INV, st, tl_spec.inv(st));
    if (k >= 0) { tstat[tid].nnew -= nn - 1 - i; vact = nact[i]; violated_inv(k, (int64_t)parent[ix], st); }
    if (NMAX) max_eval(st, (int64_t)ix);
    TL_REL0(m);
  }
  head_ix = hx;
}

static void bflush_1(void) { bflush_nw(1); }
static void bflush_2(void) { bflush_nw(2); }
static void bflush_3(void) { bflush_nw(3); }
static void bflush_4(void) { bflush_nw(4); }
static void bflush_g(void) { bflush_nw(NW); }
static void (*bflush_fn)(void);
static inline void bflush(void) { bflush_fn(); }

static void eflush(int trunc) {
  if (!BATCH || !in_search || !bn || ocap) return;
  uint64_t hx = head_ix;
  if (trunc && !no_trunc) { trunc_ix = hx; trunc_act = tl_actseq; }
  bflush();
  trunc_ix = UINT64_MAX;
  head_ix = hx;
}

static void on_fail(void) { eflush(1); }

static void close_chunk(void) {
  for (uint64_t i = ch_cur; i < ch_end; i++) parent[i] = HOLE;
  ch_cur = ch_end = 0;
}

void tl_emit_init(V *s0) {
  tstat[tid].gen++;
  for (int i = 0; i < NS; i++) if (s0[i] == VNONE) tl_fail(256, "current state is not a legal state");
#ifdef TLAC_LAZY_FCN
  int sv_ii = tl_in_init;
  tl_in_init = 0;
  for (int i = 0; i < NS; i++) if ((!tl_spec.typed || !tl_spec.typed[i]) && (s0[i] & VT) && s0[i] != VOOT) s0[i] = tl_persist(s0[i]);
#endif
  int out = tl_spec.cons && !tl_spec.cons(s0);
  V tmp[NS];
  uint32_t w[NW];
  if (tl_spec.canon_pack) {
    if (!tl_spec.canon_pack(s0, w)) outside(s0, 1);
  } else {
    if (!pack(s0, w)) outside(s0, 1);
    if (tl_spec.nsym) { memcpy(tmp, s0, (size_t)NS * sizeof(V)); tl_spec.canon(tmp); pack(tmp, w); }
  }
  int isnew = 1;
  int64_t ix = 0;
  if (!out) {
    if (tl_spec.view) {
      uint64_t vm = TL_MARK();
      V vw = tl_persist(v_norm(tl_spec.view(s0)));
      TL_REL0(vm);
      ix = insert_view(w, vw, 0xFFFFFFFFu, &isnew);
    } else {
      ix = insert(w, 0xFFFFFFFFu, &isnew);
    }
  }
  if (!isnew && !lreplay) return;
  if (LIVE && isnew && !out) {
    if (lreplay) PHC(PH_LIVEINIT, s0, (live_init((uint64_t)ix, s0), 0));
    else if (!setjmp(ljb)) PHC(PH_LIVEINIT, s0, (live_init((uint64_t)ix, s0), 0));
#ifdef TLAC_LAZY_FCN
    else tl_keep_lazy = 0;
#endif
  }
  int k = tl_spec.inv(s0);
  if (k >= 0) {
    tl_err_lock();
    printf(tl_msgs[TL_MSG_INV_INIT], tl_spec.invnames[k]);
    print_state(0, s0, 1);
    if (ofp && !odone) { fprintf(ofp, "V\t%d", k); oslots(s0); fputc('\n', ofp); }
    finish(lreplay ? 0 : 12);
  }
  k = tl_spec.initprop(s0);
  if (k >= 0) {
    tl_err_lock();
    printf(tl_msgs[TL_MSG_PROP_INIT], tl_spec.initnames[k]);
    print_state(0, s0, 1);
    if (ofp && !odone) { fprintf(ofp, "P\t%d", k); oslots(s0); fputc('\n', ofp); }
    finish(lreplay ? 0 : 13);
  }
  if (NMAX && !out) max_eval(s0, ix);
#ifdef TLAC_DUMP_DOT
  if (dot_fp && isnew && !out) dot_emit_init((uint64_t)ix, w);
#endif
#ifdef TLAC_LAZY_FCN
  tl_in_init = sv_ii;
#endif
}

static void npush(uint64_t j) {
  if (nsn == nscap) { nscap = nscap ? 2 * nscap : 64; nsuc = realloc(nsuc, nscap * 4); if (!nsuc) { perror("realloc"); exit(75); } }
  nsuc[nsn++] = (uint32_t)j;
}

static inline int rflt_hit(const uint32_t *w, uint64_t h) {
  if (NW == 1) {
    uint32_t slot = (uint32_t)h & RFLT_M;
    uint64_t bit = 1ull << (slot & 63u);
    uint64_t *vp = &rflt_v[slot >> 6];
    uint32_t x = w[0];
    if ((*vp & bit) && rflt1[slot] == x) return 1;
    rflt1[slot] = x;
    *vp |= bit;
    return 0;
  }
  if (NW == 2) {
    uint32_t slot = (uint32_t)h & RFLT_M;
    uint64_t bit = 1ull << (slot & 63u);
    uint64_t *vp = &rflt_v[slot >> 6];
    uint64_t x;
    memcpy(&x, w, 8);
    if ((*vp & bit) && rflt2[slot] == x) return 1;
    rflt2[slot] = x;
    *vp |= bit;
    return 0;
  }
  uint32_t slot = (uint32_t)h & RFLT4_M;
  uint64_t bit = 1ull << (slot & 63u);
  uint64_t *vp = &rflt_v[slot >> 6];
  uint32_t *p = rflt4 + (size_t)slot * 4u;
  if (*vp & bit) {
    if (NW == 4) {
      uint64_t a0, a1, b0, b1;
      memcpy(&a0, p, 8); memcpy(&b0, w, 8);
      memcpy(&a1, p + 2, 8); memcpy(&b1, w + 2, 8);
      if (((a0 ^ b0) | (a1 ^ b1)) == 0) return 1;
    } else if (NW == 3) {
      uint64_t a0, b0;
      memcpy(&a0, p, 8); memcpy(&b0, w, 8);
      if (a0 == b0 && p[2] == w[2]) return 1;
    } else if (p[0] == w[0]) return 1;
  }
  memcpy(p, w, (size_t)NW * 4u);
  *vp |= bit;
  return 0;
}

static inline int cons_ph(V *s1) {
  int p = tl_phase;
  tl_phase = PH_ACONS;
  int r = tl_spec.cons(s1);
  tl_phase = p;
  return r;
}

static inline int acons_ph(V *s0, V *s1) {
  int p = tl_phase;
  tl_phase = PH_ACONS;
  int r = tl_spec.acons(s0, s1);
  tl_phase = p;
  return r;
}

static __thread int emit_aid = -1;

static _Noreturn void unassigned_fail(V *s1) {
  char vs[4096];
  size_t n = 0;
  int c = 0;
  vs[0] = 0;
  const char *prev = NULL;
  for (int i = 0; i < NS; i++) if (s1[i] == VNONE && (!prev || strcmp(prev, tl_spec.slotnames[i]) != 0)) {
    prev = tl_spec.slotnames[i];
    n += (size_t)snprintf(vs + n, n < sizeof vs ? sizeof vs - n : 0, "%s%s", c++ ? ", " : "", prev);
  }
  tl_phase = PH_INCOMP; tl_phstate = s1;
  int aid = emit_aid >= 0 ? emit_aid : tl_aid;
  const char *an = aid >= 0 && tl_spec.actopnames && aid < tl_spec.nactops ? tl_spec.actopnames[aid] : NULL;
  if (an) tl_fail(175, tl_msgs[TL_MSG_INCOMP_ACT], an, c > 1 ? "s are" : " is", vs);
  tl_fail(175, tl_msgs[TL_MSG_INCOMP_NEXT], c > 1 ? "s are" : " is", vs);
}

static inline void tl_emit_impl(V *s0, V *s1, int chk) {
  if (__builtin_expect(ocap, 0)) { if (ocap == 1) oemit(s1); else if (ocap == 3) replay_emit(s0, s1, chk); else if (ocap == 4) ap_emit(s1, chk); else disk_emit(s0, s1, chk); return; }
  TL_ENTER(0);
  tstat[tid].gen++;
  cur_succ++;
  if (chk) for (int i = 0; i < NS; i++) if (s1[i] == VNONE) { no_trunc = 1; unassigned_fail(s1); }
  if (tl_spec.cons) {
    uint64_t m = TL_MARK();
    no_trunc = 1;
    if (!cons_ph(s1) || !acons_ph(s0, s1)) {
      for (int i = 0; i < NS; i++) if (s1[i] == VOOT) outside(s1, 0);
      int k = PHC(PH_INV, s1, tl_spec.inv(s1));
      if (k >= 0) { eflush(0); violated_inv(k, (int64_t)head_ix, s1); }
      k = PHC(PH_ACT, s1, tl_spec.act(s0, s1));
      if (k >= 0) { eflush(0); violated_act(k, (int64_t)head_ix, s1); }
      no_trunc = 0;
      TL_REL0(m);
      TL_LEAVE();
      return;
    }
    no_trunc = 0;
    TL_REL0(m);
  }
  V psb[NS], tmp[NS];
  V *ps = s1;
  uint32_t w[NW];
  if (!ALL_TYPED) {
    ps = psb;
    if (tl_spec.typed) {
      memcpy(psb, s1, (size_t)NS * sizeof(V));
      for (int k = 0; k < n_untyped; k++) { int i = untyped_ix[k]; TL_SITE(tl_spec.nsites + i); if (psb[i] != VOOT) psb[i] = tl_persist(psb[i]); }
    } else {
      for (int i = 0; i < NS; i++) { TL_SITE(tl_spec.nsites + i); psb[i] = tl_persist(s1[i]); }
    }
    TL_SITE(0);
  }
#if defined(TLAC_STATS) || defined(TLAC_DUMP_DOT)
  int use_rflt = 0;
#else
  int use_rflt = rflt_on;
#endif
  if (tl_spec.canon_pack) {
    if (use_rflt) {
      if (!pack(ps, w)) outside(s1, 0);
      if (rflt_hit(w, shash(w))) goto dup;
    }
    if (!tl_spec.canon_pack(ps, w)) outside(s1, 0);
  } else {
    if (!tl_spec.nsym || tl_spec.pack) {
      if (!pack(ps, w)) outside(s1, 0);
    }
    if (tl_spec.nsym) {
      if (use_rflt) {
        const uint32_t *rw = tl_spec.pack ? w : ps;
        if (rflt_hit(rw, shash(rw))) goto dup;
      }
      int sv = tl_transient;
      tl_transient = 0;
      memcpy(tmp, ps, (size_t)NS * sizeof(V));
      tl_spec.canon(tmp);
      tl_transient = sv;
      pack(tmp, w);
    }
  }
#ifdef TLAC_STATS
  if (!tl_spec.view) act_stats_record(tl_act_id, w, shash(w));
#endif
  int isnew;
  int64_t idx = 0;
  if (BATCH) {
    uint64_t h;
    if (NW == 1) {
      uint32_t x = w[0];
      h = mix64((uint64_t)x);
      if (!tl_spec.nsym && use_rflt && rflt_hit(w, h)) goto dup;
      bw[bn] = x;
    } else if (NW == 2) {
      uint64_t x;
      memcpy(&x, w, 8);
      h = mix64(x);
      if (!tl_spec.nsym && use_rflt && rflt_hit(w, h)) goto dup;
      memcpy(bw + (size_t)bn * 2, &x, 8);
    } else if (NW == 4) {
      uint64_t x0, x1;
      memcpy(&x0, w, 8);
      memcpy(&x1, w + 2, 8);
      h = shash128(x0, x1);
      if (!tl_spec.nsym && use_rflt && rflt_hit(w, h)) goto dup;
      memcpy(bw + (size_t)bn * 4, &x0, 8);
      memcpy(bw + (size_t)bn * 4 + 2, &x1, 8);
    } else if (NW == 3) {
      uint64_t x0;
      memcpy(&x0, w, 8);
      h = shash128(x0, w[2]);
      if (!tl_spec.nsym && use_rflt && rflt_hit(w, h)) goto dup;
      memcpy(bw + (size_t)bn * 3, &x0, 8);
      bw[(size_t)bn * 3 + 2] = w[2];
    } else {
      if (NW) memcpy(bw + (size_t)bn * NW, w, (size_t)NW * 4);
      h = shash(w);
    }
    bpr[bn] = (uint32_t)head_ix;
    bact[bn] = tl_actseq;
    bh[bn++] = h;
    if (bn == BK) {
      uint64_t hx = head_ix;
      bflush();
      head_ix = hx;
    }
  dup:
    if (tl_spec.nact) {
      uint64_t m = TL_MARK();
      no_trunc = 1;
      int k = PHC(PH_ACT, s1, tl_spec.act(s0, s1));
      no_trunc = 0;
      if (k >= 0) {
        eflush(0);
        violated_act(k, (int64_t)head_ix, s1);
      }
      TL_REL0(m);
    }
    TL_LEAVE();
    return;
  }
  if (tl_spec.view) {
    uint64_t vm = TL_MARK();
    V vw = tl_persist(v_norm(PHC(PH_ACT, ps, tl_spec.view(ps))));
    TL_REL0(vm);
    idx = insert_view(w, vw, (uint32_t)head_ix, &isnew);
#ifdef TLAC_STATS
    act_stats_record(tl_act_id, states + (uint64_t)idx * NW, shash(states + (uint64_t)idx * NW));
#endif
  } else {
    idx = insert(w, (uint32_t)head_ix, &isnew);
  }
  uint64_t m = TL_MARK();
#ifdef TLAC_DUMP_DOT
  if (dot_fp) dot_emit_edge(head_ix, (uint64_t)idx, isnew, w, tl_act_id);
#endif
  if (isnew && tl_spec.ninv) {
    rnlate = 0;
    int k = PHC(PH_INV, ps, tl_spec.inv(ps));
    if (k >= 0) violated_inv(k, (int64_t)head_ix, ps);
  }
  if (isnew && NMAX) max_eval(ps, idx);
  if (tl_spec.nact) {
    int k = PHC(PH_ACT, s1, tl_spec.act(s0, s1));
    if (k >= 0) violated_act(k, (int64_t)head_ix, s1);
  }
  if (LIVE && (uint64_t)idx != head_ix) {
    elog_t *l = &elogs[tid];
    elog_need(l, (uint64_t)ES);
    uint32_t *e = l->p + l->n;
    e[0] = (uint32_t)idx;
    for (int w = 1; w < ES; w++) e[w] = 0;
    l->n += (uint64_t)ES;
    l->p[cur_rec]++;
  }
  if (LIVE && isnew) npush((uint64_t)idx);
  TL_REL0(m);
  TL_LEAVE();
}

void tl_emit(V *s0, V *s1) {
  tl_emit_impl(s0, s1, 1);
}

void tl_emit_full(V *s0, V *s1) {
  tl_emit_impl(s0, s1, 0);
}

void tl_emit_a(V *s0, V *s1, int a) {
  emit_aid = a;
  tl_emit_impl(s0, s1, 1);
  emit_aid = -1;
}

static inline void sset(uint64_t v, int b) {
  atomic_fetch_or_explicit((_Atomic uint64_t *)&sbits[v * (uint64_t)SW + (uint64_t)(b >> 6)], 1ull << (b & 63), memory_order_relaxed);
}

static inline int ltab(const tl_live *L) { return L->kind == 0 || L->kind == 1 || L->kind == 3 || L->init; }

#define LEV(e) ({ uint64_t m_ = TL_MARK(); int r_ = (e); TL_REL0(m_); r_; })

static const int *gos_next(const int *P, int *nt, int *ni, int *np, const int **cs, const int **ca, const int **cons) {
  *nt = *P++; *ni = *P++; *np = *P++;
  *cs = P; P += 1 + P[0];
  *ca = P; P += 1 + P[0];
  int t = *nt < 0 ? 0 : *nt;
  *cons = P; P += t;
  for (int k = 0; k < t; k++) P += 1 + P[0];
  P += (size_t)t * (size_t)*np;
  int npem = *P++;
  for (int i = 0; i < npem; i++) for (int k = 0; k < 3; k++) P += 1 + P[0];
  return P;
}

static void live_init(uint64_t ix, V *s) {
  int nf = tl_spec.nfair, pend = 0;
  for (int l = 0; l < tl_spec.nlive; l++) {
    const tl_live *L = &tl_spec.lives[l];
    int kb = nf + 3 * l;
    if (!ltab(L)) { sset(ix, kb + 2); continue; }
    pend = 1;
    if (L->init && !LEV(L->init(s))) continue;
    sset(ix, kb + 2);
    if (L->kind == 2 || L->kind == 4) continue;
    if (LEV(L->p(s))) {
      sset(ix, kb);
      if (L->kind == 1 && LEV(L->q(s))) sset(ix, kb + 1);
    }
  }
  if (tl_spec.glive) {
    const int *P = tl_spec.glive->os;
    int nos = *P++;
    for (int o = 0; o < nos; o++) {
      int nt, ni, np;
      const int *cs, *ca, *cons;
      P = gos_next(P, &nt, &ni, &np, &cs, &ca, &cons);
      if (nt < 0) continue;
      pend = 1;
      for (int t = 0; t < ni; t++) if (cons[t] >= 0 && LEV(tl_spec.glive->sp[cons[t]](s))) sset(ix, GB0 + cons[t]);
    }
  }
  if (pend) atomic_fetch_or_explicit(&ipend[ix >> 6], 1ull << (ix & 63), memory_order_relaxed);
}

static inline int claim(uint64_t j) {
  if (j >= ninit) return 0;
  uint64_t b = 1ull << (j & 63);
  return (atomic_fetch_and_explicit(&ipend[j >> 6], ~b, memory_order_relaxed) & b) != 0;
}

static void live_after(uint64_t i, V *s0) {
  int nf = tl_spec.nfair;
  const uint32_t *rec = elogs[tid].p + cur_rec;
  uint32_t n = rec[0];
  V sv[2 * NS];
  tl_phase = PH_LIVE;
  for (int f = 0; f < nf; f++) if (LEV(tl_spec.fen[f](s0))) sset(i, f);
  if (nf) for (uint32_t x = 0; x < n; x++) {
    uint32_t *e = (uint32_t *)rec + 1 + (uint64_t)x * ES;
    unpack(states + (uint64_t)e[0] * NW, sv);
    for (int f = 0; f < nf; f++) if (sbit(i, f) && LEV(tl_spec.fstep[f](s0, sv))) e[1 + (f >> 5)] |= 1u << (f & 31);
  }
  for (int l = 0; l < tl_spec.nlive; l++) {
    const tl_live *L = &tl_spec.lives[l];
    if ((L->kind == 2 || L->kind == 4) && LEV(L->p(s0))) sset(i, nf + 3 * l);
  }
  if (claim(i)) npush(i);
  for (uint32_t x = 0; x < n; x++) {
    uint32_t j = rec[1 + (uint64_t)x * ES];
    if (claim(j)) npush(j);
  }
  if (nsn > fcap) { fcap = nsn * 2; fbuf = realloc(fbuf, fcap * 2 * (size_t)NS * sizeof(V)); if (!fbuf) { perror("realloc"); exit(75); } }
  for (uint64_t k = 0; k < nsn; k++) unpack(states + (uint64_t)nsuc[k] * NW, fbuf + k * 2 * (size_t)NS);
  for (int l = 0; l < tl_spec.nlive; l++) {
    const tl_live *L = &tl_spec.lives[l];
    if (!ltab(L)) continue;
    int kb = nf + 3 * l;
    for (uint64_t k = 0; k < nsn; k++) {
      V *sj = fbuf + k * 2 * (size_t)NS;
      if (L->init) (void)LEV(L->init(sj));
      if (L->kind == 2 || L->kind == 4) continue;
      if (LEV(L->p(sj))) sset(nsuc[k], kb);
      if (L->kind == 1 && LEV(L->q(sj))) sset(nsuc[k], kb + 1);
    }
  }
  if (tl_spec.glive) {
    const int *P = tl_spec.glive->os;
    int nos = *P++;
    for (int o = 0; o < nos; o++) {
      int nt, ni, np;
      const int *cs, *ca, *cons;
      P = gos_next(P, &nt, &ni, &np, &cs, &ca, &cons);
      if (ca[0]) {
        for (uint32_t x = 0; x < n; x++) {
          uint32_t *e = (uint32_t *)rec + 1 + (uint64_t)x * ES;
          unpack(states + (uint64_t)e[0] * NW, sv);
          for (int k = 0; k < ca[0]; k++) {
            int a = ca[1 + k], f = nf + a;
            if (LEV(tl_spec.glive->ap[a](s0, sv))) e[1 + (f >> 5)] |= 1u << (f & 31);
          }
        }
        for (int k = 0; k < ca[0]; k++) if (LEV(tl_spec.glive->ap[ca[1 + k]](s0, s0))) sset(i, GB0 + GSP + ca[1 + k]);
      }
      for (int k = 0; k < cs[0]; k++) if (LEV(tl_spec.glive->sp[cs[1 + k]](s0))) sset(i, GB0 + cs[1 + k]);
      for (int t = 0; t < nt; t++) {
        if (cons[t] < 0) continue;
        for (uint64_t k = 0; k < nsn; k++) if (LEV(tl_spec.glive->sp[cons[t]](fbuf + k * 2 * (size_t)NS))) sset(nsuc[k], GB0 + cons[t]);
      }
    }
  }
  nsn = 0;
  tl_phase = PH_NONE;
}

static void liveinit_fail(int code, const char *pre, const char *m) {
  tl_oskip = 1;
  if (lreplay) { if (tl_error_hook) tl_error_hook(); fflush(stdout); _exit(75); }
  printf("Error: %s%s\n", pre, m);
  if (code == 75) { printf("%s", tl_msgs[TL_MSG_WHILE_INIT]); print_state(0, tl_phstate, 1); }
  fflush(stdout);
  lreplay = 1;
  tl_exit_override = 75;
  tl_phase = PH_NONE;
  longjmp(ljb, 1);
}

static void expand(uint64_t i, const uint32_t *st) {
  V cur[2 * NS], s1[2 * NS];
  head_ix = i;
  tl_transient_begin();
  unpack(st, cur);
  memset(s1, 0xFF, (size_t)(2 * NS) * sizeof(V));
  cur_succ = 0;
  if (LIVE) {
    elog_t *l = &elogs[tid];
    elog_need(l, 1);
    cur_rec = l->n;
    l->p[l->n++] = 0;
    eix[i] = ((uint64_t)tid << 48) | cur_rec;
  }
#ifdef TLAC_STATS
  act_stats_begin();
#elif defined(TLAC_DUMP_DOT)
  tl_act_id = -1;
#endif
  tl_aid = -1;
  tl_phase = PH_NEXT;
  tl_spec.next(cur, s1);
  tl_phase = PH_NONE;
  tl_aid = -1;
#ifdef TLAC_STATS
  act_stats_end(tid, cur);
#endif
  if (cur_succ == 0 && tl_spec.deadlock) {
    if (ocap == 2 && !dimm) { ddead(); return; }
    eflush(0);
    tl_err_lock();
    printf("%s", tl_msgs[TL_MSG_DEADLOCK]);
    printf("%s", tl_msgs[TL_MSG_BEHAVIOR]);
    print_trace((int64_t)i, NULL);
    if (ofp && !odone) { fputc('D', ofp); opacked(st); fputc('\n', ofp); }
    finish(11);
  }
  if (LIVE) live_after(i, cur);
}

static __thread char *stk_lo;

static void oracle_abort(void) {
  if (!ofp || odone) return;
  odone = 1;
  fflush(ofp);
  close(fileno(ofp));
  int st;
  while (waitpid(opid, &st, 0) < 0 && errno == EINTR) {}
}

static void on_segv(int sig, siginfo_t *si, void *uc) {
  (void)uc;
  char *a = si->si_addr;
  if (!stk_lo || a < stk_lo - (64 << 20) || a >= stk_lo + 65536) { signal(sig, SIG_DFL); return; }
  dseg_event();
  atomic_store(&halt, 1);
  if (!in_search && !dsearch) {
    printf("%s", tl_msgs[TL_MSG_STACK_OVF]);
    fflush(stdout);
    oracle_abort();
    _exit(75);
  }
  printf(tl_msgs[TL_MSG_UNEXPECTED], "java.lang.StackOverflowError");
  printf("\n");
  stats_line();
  fflush(stdout);
  oracle_abort();
  _exit(tl_phase == PH_NEXT || tl_phase == PH_ACT ? 75 : 255);
}

static void stack_guard(void) {
  pthread_attr_t at;
  void *a;
  size_t n;
  if (pthread_getattr_np(pthread_self(), &at) == 0) {
    if (pthread_attr_getstack(&at, &a, &n) == 0) stk_lo = a;
    pthread_attr_destroy(&at);
  }
  stack_t ss = {.ss_sp = mmap(NULL, 1 << 16, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0), .ss_size = 1 << 16, .ss_flags = 0};
  if (ss.ss_sp != MAP_FAILED) sigaltstack(&ss, NULL);
}

static void *worker(void *arg) {
  tid = (int)(intptr_t)arg;
  if (tid) stack_guard();
  tl_thread_init();
#ifdef TLAC_DUMP_DOT
  dot_thread_open();
#endif
  in_search = 1;
  if (BATCH) {
    bw = malloc((size_t)BK * (size_t)(NW ? NW : 1) * 4);
    bpr = malloc(BK * 4);
    bact = malloc(BK * 4);
    bh = malloc(BK * 8);
    if (!bw || !bpr || !bact || !bh) { perror("malloc"); exit(75); }
#ifdef TLAC_NOFAST
    if (0) {
#else
    if (tl_spec.nsym || ALL_TYPED) {
#endif
      if (NW == 1) { rflt1 = malloc(RFLT_N * 4); if (!rflt1) { perror("malloc"); exit(75); } rflt_on = 1; }
      else if (NW == 2) { rflt2 = malloc(RFLT_N * 8); if (!rflt2) { perror("malloc"); exit(75); } rflt_on = 1; }
      else if (NW >= 1 && NW <= 4) { rflt4 = malloc(RFLT4_N * 16); if (!rflt4) { perror("malloc"); exit(75); } rflt_on = 1; }
    }
  }
  for (;;) {
    uint64_t ch = lvl_chunk;
    for (;;) {
      uint64_t c = atomic_fetch_add_explicit(&next_ix, ch, memory_order_relaxed);
      if (c >= lvl_hi) break;
      tl_qs();
      if (atomic_load_explicit(&halt, memory_order_relaxed)) { tl_offline(); for (;;) pause(); }
      uint64_t e = c + ch < lvl_hi ? c + ch : lvl_hi;
      for (uint64_t i = c; i < e; i++) if (parent[i] != HOLE) expand(i, states + i * NW);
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
    {
      if (bn) { tl_transient_begin(); bflush(); }
      close_chunk();
      tl_offline();
      int r = pthread_barrier_wait(&bar);
      if (r == PTHREAD_BARRIER_SERIAL_THREAD) {
        lvl_lo = lvl_hi;
        lvl_hi = atomic_load(&nalloc);
        lvl_chunk = calc_chunk(lvl_hi - lvl_lo);
        atomic_store(&next_ix, lvl_lo);
        done = lvl_lo == lvl_hi;
      }
      pthread_barrier_wait(&bar);
      if (done) break;
    }
  }
#ifdef TLAC_DUMP_DOT
  dot_thread_flush(0);
#endif
  return NULL;
}


static void on_term(int sig) { (void)sig; if (bfsdone) _exit(143); term = 1; }

static uint32_t *tag, *idx, *low, *stk, *outb, *sb, *mark, *bpar, *bq;
static uint8_t *onstk;
typedef struct { uint32_t v, pos; } frame_t;
static frame_t *cs;

static uint32_t tarjan(const uint32_t *seg, uint32_t n, uint32_t tg) {
  for (uint32_t i = 0; i < n; i++) idx[seg[i]] = 0;
  uint32_t cnt = 0, top = 0, ow = 0, nb = 0;
  for (uint32_t i = 0; i < n; i++) {
    uint32_t r = seg[i];
    if (idx[r]) continue;
    uint32_t csp = 0;
    cs[csp++] = (frame_t){r, 0};
    idx[r] = low[r] = ++cnt;
    stk[top++] = r;
    onstk[r] = 1;
    while (csp) {
      uint32_t v = cs[csp - 1].v;
      const uint32_t *rec = adj(v);
      if (cs[csp - 1].pos < rec[0]) {
        uint32_t w = rec[1 + (uint64_t)(cs[csp - 1].pos++) * ES];
        if (tag[w] != tg) continue;
        if (!idx[w]) {
          idx[w] = low[w] = ++cnt;
          stk[top++] = w;
          onstk[w] = 1;
          cs[csp++] = (frame_t){w, 0};
        } else if (onstk[w] && idx[w] < low[v]) low[v] = idx[w];
        continue;
      }
      csp--;
      if (low[v] == idx[v]) {
        sb[nb++] = ow;
        uint32_t w;
        do { w = stk[--top]; onstk[w] = 0; outb[ow++] = w; } while (w != v);
      }
      if (csp && low[v] < low[cs[csp - 1].v]) low[cs[csp - 1].v] = low[v];
    }
  }
  return nb;
}

static uint32_t mstamp;

static uint32_t *path_to(uint32_t from, uint32_t to, uint32_t tg, uint32_t *out, uint64_t *on) {
  if (from == to) return out;
  mstamp++;
  uint64_t h = 0, t = 0;
  bq[t++] = from;
  mark[from] = mstamp;
  while (h < t) {
    uint32_t v = bq[h++];
    const uint32_t *rec = adj(v);
    for (uint32_t e = 0; e < rec[0]; e++) {
      uint32_t w = rec[1 + (uint64_t)e * ES];
      if (tag[w] != tg || mark[w] == mstamp) continue;
      mark[w] = mstamp;
      bpar[w] = v;
      if (w == to) {
        uint64_t k = 0;
        for (uint32_t x = to; x != from; x = bpar[x]) k++;
        uint64_t j = k;
        for (uint32_t x = to; x != from; x = bpar[x]) out[--j] = x;
        *on += k;
        return out + k;
      }
      bq[t++] = w;
    }
  }
  tl_fail(75, "liveness: no path inside a strongly connected component");
}

static void step_labels(uint32_t a, uint32_t b, uint32_t *seen) {
  const uint32_t *rec = adj(a);
  for (uint32_t e = 0; e < rec[0]; e++) {
    const uint32_t *x = rec + 1 + (uint64_t)e * ES;
    if (x[0] == b) for (int w = 1; w < ES; w++) seen[w - 1] |= x[w];
  }
}

static uint8_t lneed[257], lsat[257];

static void lmark_node(uint32_t v, int nf, int kb) {
  for (int f = 0; f < nf; f++) if (lneed[f] == 2 && !lsat[f] && !sbit(v, f)) lsat[f] = 1;
  if (lneed[nf] == 3 && !lsat[nf] && !sbit(v, kb)) lsat[nf] = 1;
}

static void lmark_edge(const uint32_t *lab, int nf) {
  for (int f = 0; f < nf; f++) if ((lneed[f] == 1 || lneed[f] == 2) && !lsat[f] && (lab[f >> 5] >> (f & 31) & 1u)) lsat[f] = 1;
}

static int lgoal_node(uint32_t v, int nf, int kb) {
  for (int f = 0; f < nf; f++) if (lneed[f] == 2 && !lsat[f] && !sbit(v, f)) return 1;
  return lneed[nf] == 3 && !lsat[nf] && !sbit(v, kb);
}

static int lgoal_edge(const uint32_t *lab, int nf) {
  for (int f = 0; f < nf; f++) if ((lneed[f] == 1 || lneed[f] == 2) && !lsat[f] && (lab[f >> 5] >> (f & 31) & 1u)) return 1;
  return 0;
}

static uint64_t lcycle(uint32_t e, const uint32_t *scc, uint32_t k, uint32_t tg, int nf, int kb, uint32_t *cyc) {
  int rf[257], R = 0;
  for (int f = 0; f <= nf; f++) if (lneed[f]) rf[R++] = f;
  if (R > 20 || ((uint64_t)k << R) > (1u << 24)) return 0;
  uint32_t full = (1u << R) - 1, M = 1u << R;
  for (uint32_t i = 0; i < k; i++) idx[scc[i]] = i;
  uint32_t m0 = 0;
  for (int j = 0; j < R; j++) {
    int f = rf[j];
    if ((f < nf && lneed[f] == 2 && !sbit(e, f)) || (f == nf && !sbit(e, kb))) m0 |= 1u << j;
  }
  if (m0 == full) { cyc[0] = e; return 1; }
  uint64_t S = (uint64_t)k * M;
  uint32_t *par = malloc(S * 4), *qq = malloc(S * 4);
  memset(par, 0xFF, S * 4);
  uint64_t h = 0, t = 0, goal = NONE;
  uint32_t s0 = idx[e] * M + m0;
  par[s0] = s0;
  qq[t++] = s0;
  while (h < t && goal == NONE) {
    uint32_t c = qq[h++], v = scc[c / M], m = c % M;
    const uint32_t *rec = adj(v);
    for (uint32_t x = 0; x < rec[0]; x++) {
      const uint32_t *ed = rec + 1 + (uint64_t)x * ES;
      uint32_t w = ed[0];
      if (tag[w] != tg) continue;
      uint32_t m2 = m;
      for (int j = 0; j < R; j++) {
        int f = rf[j];
        if (f < nf) {
          if (ed[1 + (f >> 5)] >> (f & 31) & 1u) m2 |= 1u << j;
          else if (lneed[f] == 2 && !sbit(w, f)) m2 |= 1u << j;
        } else if (!sbit(w, kb)) m2 |= 1u << j;
      }
      uint32_t d = idx[w] * M + m2;
      if (par[d] != NONE) continue;
      par[d] = c;
      if (w == e && m2 == full) { goal = d; break; }
      qq[t++] = d;
    }
  }
  uint64_t n = 0;
  if (goal != NONE) {
    for (uint32_t c = (uint32_t)goal; c != s0; c = par[c]) n++;
    n++;
    uint64_t q = n;
    for (uint32_t c = (uint32_t)goal; c != s0; c = par[c]) cyc[--q] = scc[c / M];
    cyc[0] = e;
  }
  free(par);
  free(qq);
  return n;
}

static _Noreturn void lasso(int kind, int kb, const uint32_t *scc, uint32_t k, uint32_t tg, const uint32_t *order, uint64_t norder,
                            const uint32_t *pb, const uint32_t *pa, const uint8_t *en_any, const uint8_t *nen_any) {
  int nf = tl_spec.nfair;
  uint32_t e = NONE;
  for (uint64_t i = 0; i < norder && e == NONE; i++) if (tag[order[i]] == tg) e = order[i];
  uint64_t np = 0;
  uint32_t r = e;
  for (uint32_t x = e; x != NONE; x = pb[x]) { np++; r = x; }
  for (uint32_t x = pa[r]; x != NONE; x = pa[x]) np++;
  uint32_t *pre = malloc(np * 4);
  uint64_t j = np;
  for (uint32_t x = e; x != NONE; x = pb[x]) pre[--j] = x;
  for (uint32_t x = pa[r]; x != NONE; x = pa[x]) pre[--j] = x;
  for (int f = 0; f < nf; f++) lneed[f] = tl_spec.fstrong[f] ? (en_any[f] ? 1 : 0) : (nen_any[f] ? 2 : 1);
  lneed[nf] = kind == 2 ? 3 : 0;
  memset(lsat, 0, sizeof lsat);
  uint32_t *cyc = malloc(((uint64_t)k + 1) * 4 * (uint64_t)(nf + 3));
  uint64_t nc = lcycle(e, scc, k, tg, nf, kb, cyc);
  if (!nc) {
  cyc[nc++] = e;
  lmark_node(e, nf, kb);
  uint32_t cur = e;
  for (;;) {
    int open = 0;
    for (int f = 0; f <= nf; f++) if (lneed[f] && !lsat[f]) open = 1;
    if (!open) break;
    mstamp++;
    uint64_t h = 0, t = 0;
    bq[t++] = cur;
    mark[cur] = mstamp;
    uint32_t fv = NONE, fw = NONE;
    const uint32_t *flab = NULL;
    while (h < t && fv == NONE) {
      uint32_t v = bq[h++];
      const uint32_t *rec = adj(v);
      for (uint32_t x = 0; x < rec[0]; x++) {
        const uint32_t *ed = rec + 1 + (uint64_t)x * ES;
        uint32_t w = ed[0];
        if (tag[w] != tg) continue;
        if (lgoal_edge(ed + 1, nf) || (mark[w] != mstamp && lgoal_node(w, nf, kb))) { fv = v; fw = w; flab = ed + 1; break; }
        if (mark[w] == mstamp) continue;
        mark[w] = mstamp;
        bpar[w] = v;
        bq[t++] = w;
      }
    }
    if (fv == NONE) tl_fail(75, "liveness: no path inside a strongly connected component");
    uint64_t len = 0;
    for (uint32_t x = fv; x != cur; x = bpar[x]) len++;
    uint64_t b = nc;
    nc += len;
    for (uint32_t x = fv, q = (uint32_t)nc; x != cur; x = bpar[x]) cyc[--q] = x;
    cyc[nc++] = fw;
    for (uint64_t i = b; i < nc; i++) {
      uint32_t lab[8] = {0};
      step_labels(cyc[i - 1], cyc[i], lab);
      lmark_edge(lab, nf);
      lmark_node(cyc[i], nf, kb);
    }
    lmark_edge(flab, nf);
    cur = fw;
  }
  path_to(cur, e, tg, cyc + nc, &nc);
  }
  tl_err_lock();
  printf("%s", tl_msgs[TL_MSG_TEMPORAL]);
  int n = 1;
  for (uint64_t i = 0; i < np; i++, n++) print_packed(n, states + (uint64_t)pre[i] * NW, n == 1);
  for (uint64_t i = 1; i + 1 < nc; i++, n++) print_packed(n, states + (uint64_t)cyc[i] * NW, 0);
  if (nc == 1) printf(tl_msgs[TL_MSG_STUTTER], n);
  else printf(tl_msgs[TL_MSG_BACK_ULL], (unsigned long long)np);
  finish(13);
}

typedef struct { uint32_t to, s; const uint32_t *ed; } gedge_t;
static gedge_t *ge;
static uint64_t *goff;
static uint32_t *gst, *gtn, *gpar, *gcomp;
static uint8_t *gea;

static int gabit(const gedge_t *x, int a) {
  int f = tl_spec.nfair + a;
  return x->ed ? (int)(x->ed[1 + (f >> 5)] >> (f & 31) & 1u) : sbit(x->s, GB0 + GSP + a);
}

static uint32_t gpath(uint32_t from, int (*goal)(uint32_t, const void *), const void *arg, uint32_t cid, uint32_t *out, uint64_t *n) {
  mstamp++;
  uint64_t h = 0, t = 0;
  bq[t++] = from;
  mark[from] = mstamp;
  while (h < t) {
    uint32_t v = bq[h++];
    if (goal(v, arg)) {
      uint64_t k = 0;
      for (uint32_t x = v; x != from; x = bpar[x]) k++;
      uint64_t j = *n + k;
      for (uint32_t x = v; x != from; x = bpar[x]) out[--j] = x;
      *n += k;
      return v;
    }
    for (uint64_t e = goff[v]; e < goff[v + 1]; e++) {
      uint32_t w = ge[e].to;
      if (!gea[e] || gcomp[w] != cid || mark[w] == mstamp) continue;
      mark[w] = mstamp;
      bpar[w] = v;
      bq[t++] = w;
    }
  }
  tl_fail(75, "liveness: no path inside a strongly connected component");
}

typedef struct { int kind, idx, np; const int *ful; } ggoal_t;
static int ggoal(uint32_t v, const void *a) {
  const ggoal_t *g = a;
  if (g->kind == 0) return sbit(gst[v], GB0 + g->idx);
  if (g->kind == 1) return g->ful[(uint64_t)gtn[v] * g->np + g->idx];
  if (g->kind == 2) return v == (uint32_t)g->idx;
  for (uint64_t e = goff[v]; e < goff[v + 1]; e++) if (gea[e] && gcomp[ge[e].to] == gcomp[v] && gabit(&ge[e], g->idx)) return 1;
  return 0;
}

static _Noreturn void glasso(uint32_t e, uint32_t cid, const int *aes, const int *aea, int np, const int *ful, uint64_t cap) {
  uint64_t npre = 0;
  for (uint32_t x = e; x != NONE; x = gpar[x]) npre++;
  uint32_t *pre = malloc(npre * 4);
  uint64_t j = npre;
  for (uint32_t x = e; x != NONE; x = gpar[x]) pre[--j] = x;
  uint32_t *cyc = malloc(cap * 4);
  uint64_t nc = 0;
  cyc[nc++] = e;
  uint32_t cur = e;
  for (int i = 0; i < aes[0]; i++) {
    ggoal_t g = {0, aes[1 + i], np, ful};
    int done_ = 0;
    for (uint64_t k = 0; k < nc && !done_; k++) done_ = ggoal(cyc[k], &g);
    if (!done_) cur = gpath(cur, ggoal, &g, cid, cyc, &nc);
  }
  for (int i = 0; i < np; i++) {
    ggoal_t g = {1, i, np, ful};
    int done_ = 0;
    for (uint64_t k = 0; k < nc && !done_; k++) done_ = ggoal(cyc[k], &g);
    if (!done_) cur = gpath(cur, ggoal, &g, cid, cyc, &nc);
  }
  for (int i = 0; i < aea[0]; i++) {
    int a = aea[1 + i], done_ = 0;
    for (uint64_t k = 0; k + 1 < nc && !done_; k++)
      for (uint64_t x = goff[cyc[k]]; x < goff[cyc[k] + 1] && !done_; x++) done_ = gea[x] && ge[x].to == cyc[k + 1] && gabit(&ge[x], a);
    if (done_) continue;
    ggoal_t g = {3, a, np, ful};
    cur = gpath(cur, ggoal, &g, cid, cyc, &nc);
    for (uint64_t x = goff[cur]; x < goff[cur + 1]; x++) if (gea[x] && gcomp[ge[x].to] == cid && gabit(&ge[x], a)) { cur = ge[x].to; cyc[nc++] = cur; break; }
  }
  if (cur != e) {
    ggoal_t g = {2, (int)e, np, ful};
    gpath(cur, ggoal, &g, cid, cyc, &nc);
  } else if (nc == 1) {
    int self = 0;
    for (uint64_t x = goff[e]; x < goff[e + 1] && !self; x++) self = gea[x] && ge[x].to == e;
    if (self) cyc[nc++] = e;
    else {
      ggoal_t g = {2, (int)e, np, ful};
      for (uint64_t x = goff[e]; x < goff[e + 1]; x++) if (gea[x] && gcomp[ge[x].to] == cid) { cyc[nc++] = ge[x].to; gpath(ge[x].to, ggoal, &g, cid, cyc, &nc); break; }
    }
  }
  tl_err_lock();
  printf("%s", tl_msgs[TL_MSG_TEMPORAL]);
  int n = 1;
  uint32_t last = NONE;
  for (uint64_t i = 0; i < npre; i++) if (gst[pre[i]] != last) { last = gst[pre[i]]; print_packed(n, states + (uint64_t)last * NW, n == 1); n++; }
  int np0 = n - 1;
  uint64_t ce = nc - 1;
  while (ce > 1 && gst[cyc[ce - 1]] == gst[e]) ce--;
  for (uint64_t i = 1; i < ce; i++) if (gst[cyc[i]] != last) { last = gst[cyc[i]]; print_packed(n, states + (uint64_t)last * NW, 0); n++; }
  if (n == np0 + 1) printf(tl_msgs[TL_MSG_STUTTER], n);
  else printf(tl_msgs[TL_MSG_BACK_INT], np0);
  finish(13);
}

static void gcheck(uint64_t N) {
  const int *P = tl_spec.glive->os;
  int nos = *P++;
  for (int o = 0; o < nos; o++) {
    int nt = *P++, ni = *P++, np = *P++, tab = nt >= 0;
    if (!tab) nt = 0;
    P += 1 + P[0];
    P += 1 + P[0];
    const int *cons = P;
    P += nt;
    const int **nx = malloc(((size_t)nt + 1) * sizeof(int *));
    for (int t = 0; t < nt; t++) { nx[t] = P; P += 1 + P[0]; }
    const int *ful = P;
    P += (size_t)nt * (size_t)np;
    int npem = *P++;
    const int *pems = P;
    for (int i = 0; i < npem; i++) for (int k = 0; k < 3; k++) P += 1 + P[0];
    uint64_t T = tab ? (uint64_t)nt : 1, M = N * T;
    if (!T) { free(nx); continue; }
    if (M >= NONE) tl_fail(75, "liveness: behaviour graph too large");
    uint32_t *id = malloc(M * 4);
    memset(id, 0xFF, M * 4);
    uint64_t cap = 1024, ecap = 4096, nn = 0, ne = 0;
    gst = malloc(cap * 4); gtn = malloc(cap * 4); gpar = malloc(cap * 4);
    ge = malloc(ecap * sizeof(gedge_t));
    goff = malloc((cap + 1) * 8);
#define GVALID(s, t) (!tab || cons[t] < 0 || sbit(s, GB0 + cons[t]))
#define GADD(s, t, p) do { uint64_t k_ = (uint64_t)(s) * T + (t); if (id[k_] == NONE) { \
      if (nn == cap) { cap *= 2; gst = realloc(gst, cap * 4); gtn = realloc(gtn, cap * 4); gpar = realloc(gpar, cap * 4); goff = realloc(goff, (cap + 1) * 8); } \
      id[k_] = (uint32_t)nn; gst[nn] = (uint32_t)(s); gtn[nn] = (uint32_t)(t); gpar[nn] = (p); nn++; } } while (0)
    for (uint64_t s = 0; s < ninit; s++) {
      if (!tab) GADD(s, 0, NONE);
      else for (int t = 0; t < ni; t++) if (GVALID(s, t)) GADD(s, t, NONE);
    }
    for (uint64_t v = 0; v < nn; v++) {
      goff[v] = ne;
      uint32_t s = gst[v];
      int t = (int)gtn[v];
      const uint32_t *rec = adj(s);
      int nts = tab ? nx[t][0] : 1;
      for (int64_t x = -1; x < (int64_t)rec[0]; x++) {
        uint32_t s1 = x < 0 ? s : rec[1 + (uint64_t)x * ES];
        const uint32_t *ed = x < 0 ? NULL : rec + 1 + (uint64_t)x * ES;
        for (int k = 0; k < nts; k++) {
          int t1 = tab ? nx[t][1 + k] : 0;
          if (!GVALID(s1, t1)) continue;
          GADD(s1, t1, (uint32_t)v);
          if (ne == ecap) { ecap *= 2; ge = realloc(ge, ecap * sizeof(gedge_t)); }
          ge[ne++] = (gedge_t){id[(uint64_t)s1 * T + t1], s, ed};
        }
      }
    }
    goff[nn] = ne;
#undef GADD
#undef GVALID
    free(id);
    gea = malloc(ne + 1);
    gcomp = malloc(((size_t)nn + 1) * 4);
    uint32_t *gidx = malloc(((size_t)nn + 1) * 4), *glow = malloc(((size_t)nn + 1) * 4), *gstk = malloc(((size_t)nn + 1) * 4);
    uint64_t *gpos = malloc(((size_t)nn + 1) * 8);
    uint32_t *gcs = malloc(((size_t)nn + 1) * 4), *cmem = malloc(((size_t)nn + 1) * 4);
    uint8_t *gon = malloc((size_t)nn + 1);
    const int *pm = pems;
    for (int pi = 0; pi < npem; pi++) {
      const int *aes = pm, *aea = aes + 1 + aes[0], *eaa = aea + 1 + aea[0];
      pm = eaa + 1 + eaa[0];
      for (uint64_t e = 0; e < ne; e++) {
        int ok = 1;
        for (int i = 0; i < eaa[0] && ok; i++) ok = gabit(&ge[e], eaa[1 + i]);
        gea[e] = (uint8_t)ok;
      }
      memset(gidx, 0, (size_t)nn * 4);
      memset(gon, 0, nn);
      for (uint64_t v = 0; v < nn; v++) gcomp[v] = NONE;
      uint32_t cnt = 0, top = 0, ncomp = 0;
      for (uint64_t r = 0; r < nn; r++) {
        if (gidx[r]) continue;
        uint32_t csp = 0;
        gcs[csp++] = (uint32_t)r;
        gpos[r] = goff[r];
        gidx[r] = glow[r] = ++cnt;
        gstk[top++] = (uint32_t)r;
        gon[r] = 1;
        while (csp) {
          uint32_t v = gcs[csp - 1];
          if (gpos[v] < goff[v + 1]) {
            uint64_t e = gpos[v]++;
            if (!gea[e]) continue;
            uint32_t w = ge[e].to;
            if (!gidx[w]) {
              gidx[w] = glow[w] = ++cnt;
              gstk[top++] = w;
              gon[w] = 1;
              gpos[w] = goff[w];
              gcs[csp++] = w;
            } else if (gon[w] && gidx[w] < glow[v]) glow[v] = gidx[w];
            continue;
          }
          csp--;
          if (csp && glow[v] < glow[gcs[csp - 1]]) glow[gcs[csp - 1]] = glow[v];
          if (glow[v] != gidx[v]) continue;
          uint32_t kn = 0, w, cid = ncomp++;
          do { w = gstk[--top]; gon[w] = 0; gcomp[w] = cid; cmem[kn++] = w; } while (w != v);
          int ok = kn > 1;
          for (uint64_t e = goff[v]; e < goff[v + 1] && !ok; e++) ok = gea[e] && ge[e].to == v;
          for (int i = 0; i < aes[0] && ok; i++) {
            int f = 0;
            for (uint32_t k = 0; k < kn && !f; k++) f = sbit(gst[cmem[k]], GB0 + aes[1 + i]);
            ok = f;
          }
          for (int i = 0; i < np && ok; i++) {
            int f = 0;
            for (uint32_t k = 0; k < kn && !f; k++) f = ful[(uint64_t)gtn[cmem[k]] * np + i];
            ok = f;
          }
          for (int i = 0; i < aea[0] && ok; i++) {
            int f = 0;
            for (uint32_t k = 0; k < kn && !f; k++)
              for (uint64_t e = goff[cmem[k]]; e < goff[cmem[k] + 1] && !f; e++) f = gea[e] && gcomp[ge[e].to] == cid && gabit(&ge[e], aea[1 + i]);
            ok = f;
          }
          if (!ok) continue;
          uint32_t e0 = cmem[0];
          for (uint32_t k = 1; k < kn; k++) if (cmem[k] < e0) e0 = cmem[k];
          free(bq); free(bpar); free(mark);
          bq = malloc(((size_t)nn + 1) * 4); bpar = malloc(((size_t)nn + 1) * 4); mark = calloc((size_t)nn + 1, 4);
          glasso(e0, cid, aes, aea, np, ful, 2 * (uint64_t)kn * (uint64_t)(aes[0] + aea[0] + np + 2) + 4);
        }
      }
    }
    free(gea); free(gcomp); free(gidx); free(glow); free(gstk); free(gpos); free(gcs); free(cmem); free(gon);
    free(ge); free(goff); free(gst); free(gtn); free(gpar); free(nx);
  }
}

static const uint32_t *ldep;
static int dep_cmp(const void *a, const void *b) {
  uint32_t x = ldep[*(const uint32_t *)a], y = ldep[*(const uint32_t *)b];
  return x < y ? -1 : x > y ? 1 : *(const uint32_t *)a < *(const uint32_t *)b ? -1 : 1;
}

static void live_check(void) {
  uint64_t N = atomic_load(&nalloc);
  int nf = tl_spec.nfair;
  if (nf > 256) tl_fail(75, "liveness: more than 256 fairness conditions");
  printf("Checking temporal properties for the complete state space with %llu total distinct states\n", (unsigned long long)N);
  fflush(stdout);
  size_t B = (size_t)N * 4 + 4;
  uint32_t *pa_own = malloc(B), *pb = malloc(B), *q = malloc(B), *work = malloc(B);
  tag = malloc(B); idx = malloc(B); low = malloc(B); stk = malloc(B); outb = malloc(B); sb = malloc(B);
  mark = calloc(N + 1, 4); bpar = malloc(B); bq = malloc(B);
  onstk = calloc(N + 1, 1);
  cs = malloc((N + 1) * sizeof(frame_t));
  uint8_t *reach = malloc(N + 1), *inq = onstk, *accs = NULL;
  uint32_t *dep = bpar, *dd = low, *qf = stk, *rr = outb;
  uint64_t acap = 0;
  typedef struct { uint32_t s, n, tg; } seg_t;
  uint64_t segcap = 1024, nseg;
  seg_t *segs = malloc(segcap * sizeof(seg_t));
  uint8_t en_any[256], nen_any[256], taken[256], bad[256];
  for (int l = 0; l < tl_spec.nlive; l++) {
    const tl_live *L = &tl_spec.lives[l];
    int kind = L->kind, kb = nf + 3 * l;
    const uint32_t *pa = parent;
    if (L->init) {
      memset(reach, 0, N);
      uint64_t h = 0, t = 0;
      for (uint64_t v = 0; v < ninit; v++) if (sbit(v, kb + 2)) { reach[v] = 1; pa_own[v] = NONE; dep[v] = 0; q[t++] = (uint32_t)v; }
      while (h < t) {
        uint32_t v = q[h++];
        const uint32_t *rec = adj(v);
        for (uint32_t e = 0; e < rec[0]; e++) {
          uint32_t w = rec[1 + (uint64_t)e * ES];
          if (!reach[w]) { reach[w] = 1; pa_own[w] = v; dep[w] = dep[v] + 1; q[t++] = w; }
        }
      }
      pa = pa_own;
    } else {
      memset(reach, 1, N);
      for (uint64_t v = 0; v < N; v++) dep[v] = parent[v] == NONE ? 0 : parent[v] == HOLE ? NONE : dep[parent[v]] + 1;
    }
#define INR(v) (kind == 0 || kind == 4 ? !sbit(v, kb) : kind == 1 ? !sbit(v, kb + 1) : 1)
#define INS(v) (kind == 0 || kind == 2 ? sbit(v, kb + 2) && INR(v) : reach[v] && (kind == 1 ? sbit(v, kb) && !sbit(v, kb + 1) : !sbit(v, kb)))
    memset(tag, 0, B);
    uint64_t nr = 0, qh = 0, qw = 0, qt = 0, ri = 0;
    for (uint64_t v = 0; v < N; v++) if (INS(v)) rr[nr++] = (uint32_t)v;
    ldep = dep;
    qsort(rr, nr, 4, dep_cmp);
    while (ri < nr || qh < qw) {
      uint32_t v, from, dv;
      if (ri < nr && (qh == qw || dep[rr[ri]] <= dd[work[qh]])) { v = rr[ri++]; from = NONE; dv = dep[v]; }
      else { v = work[qh++]; from = qf[v]; dv = dd[v]; }
      if (tag[v]) continue;
      tag[v] = 1; pb[v] = from; dd[v] = dv; q[qt++] = v;
      const uint32_t *rec = adj(v);
      for (uint32_t e = 0; e < rec[0]; e++) {
        uint32_t w = rec[1 + (uint64_t)e * ES];
        if (!tag[w] && !inq[w] && INR(w)) { inq[w] = 1; qf[w] = v; dd[w] = dv + 1; work[qw++] = w; }
      }
    }
    memcpy(work, q, qt * 4);
    memset(onstk, 0, N);
    uint32_t tagc = 1;
    nseg = 0;
    if (qt) segs[nseg++] = (seg_t){0, (uint32_t)qt, 1};
    while (nseg) {
      seg_t sg = segs[--nseg];
      uint32_t nb = tarjan(work + sg.s, sg.n, sg.tg);
      memcpy(work + sg.s, outb, (size_t)sg.n * 4);
      sb[nb] = sg.n;
      for (uint32_t c = 0; c < nb; c++) {
        uint32_t *K = work + sg.s + sb[c], kn = sb[c + 1] - sb[c], tn = ++tagc;
        int acc = kind != 2;
        memset(en_any, 0, (size_t)nf); memset(nen_any, 0, (size_t)nf); memset(taken, 0, (size_t)nf);
        for (uint32_t i = 0; i < kn; i++) tag[K[i]] = tn;
        for (uint32_t i = 0; i < kn; i++) {
          uint32_t v = K[i];
          for (int f = 0; f < nf; f++) { if (sbit(v, f)) en_any[f] = 1; else nen_any[f] = 1; }
          if (kind == 2 && !sbit(v, kb)) acc = 1;
          const uint32_t *rec = adj(v);
          for (uint32_t e = 0; e < rec[0]; e++) {
            const uint32_t *ed = rec + 1 + (uint64_t)e * ES;
            if (tag[ed[0]] != tn) continue;
            for (int f = 0; f < nf; f++) if (ed[1 + (f >> 5)] >> (f & 31) & 1u) taken[f] = 1;
          }
        }
        int anybad = 0;
        for (int f = 0; f < nf; f++) { bad[f] = tl_spec.fstrong[f] && en_any[f] && !taken[f]; anybad |= bad[f]; }
        if (anybad) {
          uint32_t w = 0;
          for (uint32_t i = 0; i < kn; i++) {
            int rm = 0;
            for (int f = 0; f < nf && !rm; f++) rm = bad[f] && sbit(K[i], f);
            if (rm) tag[K[i]] = 0; else K[w++] = K[i];
          }
          if (w) {
            if (nseg == segcap) { segcap *= 2; segs = realloc(segs, segcap * sizeof(seg_t)); if (!segs) { perror("realloc"); exit(75); } }
            segs[nseg++] = (seg_t){(uint32_t)(K - work), w, tn};
          }
          continue;
        }
        int ok = acc;
        for (int f = 0; f < nf && ok; f++) if (!tl_spec.fstrong[f]) ok = nen_any[f] || taken[f];
        if (!ok) continue;
        if (tn / 8 >= acap) {
          uint64_t nc = (tn / 8 + 1) * 2;
          accs = realloc(accs, nc);
          if (!accs) { perror("realloc"); exit(75); }
          memset(accs + acap, 0, nc - acap);
          acap = nc;
        }
        accs[tn / 8] |= (uint8_t)(1u << (tn % 8));
      }
    }
    uint32_t btn = 0;
    for (uint64_t i = 0; i < qt && !btn; i++) { uint32_t t = tag[q[i]]; if (t / 8 < acap && (accs[t / 8] >> (t % 8) & 1u)) btn = t; }
    if (btn) {
      uint32_t bk = 0;
      memset(en_any, 0, (size_t)nf); memset(nen_any, 0, (size_t)nf);
      for (uint64_t i = 0; i < qt; i++) {
        uint32_t v = q[i];
        if (tag[v] != btn) continue;
        outb[bk++] = v;
        for (int f = 0; f < nf; f++) { if (sbit(v, f)) en_any[f] = 1; else nen_any[f] = 1; }
      }
      lasso(kind, kb, outb, bk, btn, q, qt, pb, pa, en_any, nen_any);
    }
    if (accs) memset(accs, 0, acap);
#undef INR
#undef INS
  }
  if (tl_spec.glive) gcheck(N);
}

#define DKB 6
#define DK (1u << DKB)
#define DKMAX 0xFFFFFFull
#define DROOT UINT64_MAX
#define DHOLE (UINT64_MAX - 1)
#define DCH 256u
static int DW, DKW, ddone, nlev, flcap, dL;
static size_t RS, VS, DWS, DWO, DGO;
static uint64_t DMEM, dprev, dbcap0;
static atomic_uint dvchk;
static uint64_t dblim;

static uint64_t davail(void) {
  uint64_t v = tl_val_bytes();
  return v < DMEM / 4 * 3 ? DMEM - v : DMEM / 4;
}

static const char *ddir;
typedef struct { int fd; uint64_t off[DK + 1]; } drun_t;
static drun_t *druns;
static uint64_t druns_n, druns_cap;
static pthread_mutex_t drun_mu = PTHREAD_MUTEX_INITIALIZER;
static int vfd[DK];
static uint64_t vn[DK];
static int *flfd;
static uint64_t *fln;
static _Atomic uint64_t *dblk;
static uint64_t *drb, *droff;
static int dP, *drfd;
static _Atomic uint64_t *drlen;
static _Atomic uint64_t dnext, dbk, drk, dnew_n, ev_key = UINT64_MAX, dwr, drd, dlive, dpeak;
static int ev_type;
static uint8_t *ev_rec;
static atomic_int evlk, dtermed;
typedef struct { int set; _Atomic int64_t v; uint64_t lvl, gen; uint32_t *w; } dmx_t;
static dmx_t *dmx;
static atomic_int dmxlk;
static __thread int djon, demit, dmerging, dperr;
static __thread uint32_t dpact, dvact;
static __thread int dcollect;
static __thread uint64_t dcn, dccap;
static __thread uint8_t *dcw;
static __thread uint64_t dvk;
static __thread uint64_t dcur_key, dbn, dbcap, dnloc;
static __thread const uint8_t *dcur_w;
static __thread sigjmp_buf djb;
static __thread uint8_t *dbuf, *drbuf;
typedef struct { uint64_t k, i; } dkv_t;
static __thread dkv_t *dkva, *dkvt;
typedef struct { uint8_t *b; size_t n; } dst_t;
static __thread dst_t *dstage;
static size_t dstcap;

static _Noreturn void dio_fail(const char *what) {
  perror(what);
  fflush(stdout);
  _exit(75);
}

static int dtmp(void) {
  size_t n = strlen(ddir) + 16;
  char *p = malloc(n);
  if (!p) dio_fail("malloc");
  snprintf(p, n, "%s/tlac-XXXXXX", ddir);
  int fd = mkstemp(p);
  if (fd < 0) dio_fail("TLAC_DISK");
  unlink(p);
  free(p);
  return fd;
}

static void dlive_add(int64_t n) {
  uint64_t v = atomic_fetch_add(&dlive, (uint64_t)n) + (uint64_t)n, o = atomic_load(&dpeak);
  while (n > 0 && v > o && !atomic_compare_exchange_weak(&dpeak, &o, v)) {}
}

static void dwrite(int fd, const void *b, size_t n, uint64_t off) {
  const char *c = b;
  atomic_fetch_add_explicit(&dwr, n, memory_order_relaxed);
  while (n) {
    ssize_t w = pwrite(fd, c, n, (off_t)off);
    if (w < 0) { if (errno == EINTR) continue; dio_fail("TLAC_DISK write"); }
    c += w; n -= (size_t)w; off += (uint64_t)w;
  }
}

static void dread(int fd, void *b, size_t n, uint64_t off) {
  char *c = b;
  atomic_fetch_add_explicit(&drd, n, memory_order_relaxed);
  while (n) {
    ssize_t r = pread(fd, c, n, (off_t)off);
    if (r < 0) { if (errno == EINTR) continue; dio_fail("TLAC_DISK read"); }
    if (r == 0) { errno = EIO; dio_fail("TLAC_DISK short read"); }
    c += r; n -= (size_t)r; off += (uint64_t)r;
  }
}

static void *dmap(size_t n) {
  void *p = mmap(NULL, n ? n : 1, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) dio_fail("mmap");
  return p;
}

static void *dalloc(size_t n) {
  void *p = malloc(n ? n : 1);
  if (!p) dio_fail("malloc");
  return p;
}

static inline uint64_t dhash(const uint8_t *w) { return shash_nw((const uint32_t *)w, DKW); }
static inline uint64_t dgen(const uint8_t *r) { uint64_t g; memcpy(&g, r + DGO, 8); return g; }
static inline int dcmp(uint64_t ha, const uint8_t *a, uint64_t hb, const uint8_t *b) {
  if (ha != hb) return ha < hb ? -1 : 1;
  return memcmp(a, b, VS);
}

static void dradix(dkv_t *a, dkv_t *t, uint64_t n) {
  uint64_t *c = dalloc(65536 * 8);
  dkv_t *src = a, *dst = t;
  for (int s = 0; s < 64; s += 16) {
    memset(c, 0, 65536 * 8);
    for (uint64_t i = 0; i < n; i++) c[(src[i].k >> s) & 0xFFFF]++;
    if (n && c[(src[0].k >> s) & 0xFFFF] == n) continue;
    uint64_t sum = 0;
    for (int d = 0; d < 65536; d++) { uint64_t x = c[d]; c[d] = sum; sum += x; }
    for (uint64_t i = 0; i < n; i++) dst[c[(src[i].k >> s) & 0xFFFF]++] = src[i];
    dkv_t *x = src; src = dst; dst = x;
  }
  if (src != a) memcpy(a, src, n * sizeof(dkv_t));
  free(c);
}

static void dsort_words(dkv_t *a, uint64_t n, const uint8_t *base, size_t sz) {
  for (uint64_t i = 0; i < n;) {
    uint64_t j = i + 1;
    while (j < n && a[j].k == a[i].k) j++;
    for (uint64_t x = i + 1; x < j; x++) {
      dkv_t v = a[x];
      uint64_t y = x;
      while (y > i) {
        const uint8_t *pa = base + a[y - 1].i * sz, *pb = base + v.i * sz;
        int c = memcmp(pa, pb, VS);
        if (c < 0 || (c == 0 && (!DWO || sz != RS || dgen(pa) <= dgen(pb)))) break;
        a[y] = a[y - 1]; y--;
      }
      a[y] = v;
    }
    i = j;
  }
}

typedef struct { int fd; uint8_t *b; size_t cap, n; uint64_t off; } dw_t;
static void dw_init(dw_t *w, int fd, size_t sz) {
  w->fd = fd; w->cap = ((1u << 20) / sz + 1) * sz; w->n = 0; w->off = 0;
  w->b = dalloc(w->cap);
}
static inline void dw_put(dw_t *w, const void *p, size_t sz) {
  if (w->n + sz > w->cap) { dwrite(w->fd, w->b, w->n, w->off); w->off += w->n; w->n = 0; }
  memcpy(w->b + w->n, p, sz);
  w->n += sz;
}
static void dw_done(dw_t *w) {
  if (w->n) dwrite(w->fd, w->b, w->n, w->off);
  w->off += w->n;
  free(w->b);
}

typedef struct { int fd; uint64_t off, end; uint8_t *b; size_t cap, pos, len, sz; const uint8_t *cur; uint64_t h; } dr_t;
static int dr_next(dr_t *r) {
  if (r->pos + r->sz > r->len) {
    if (r->off >= r->end) { r->cur = NULL; return 0; }
    size_t n = r->end - r->off < r->cap ? (size_t)(r->end - r->off) : r->cap;
    dread(r->fd, r->b, n, r->off);
    r->off += n; r->len = n; r->pos = 0;
  }
  r->cur = r->b + r->pos;
  r->pos += r->sz;
  r->h = dhash(r->cur);
  return 1;
}
static void dr_init(dr_t *r, int fd, uint64_t off, uint64_t end, size_t sz, size_t cap) {
  r->fd = fd; r->off = off; r->end = end; r->sz = sz; r->cap = cap; r->pos = r->len = 0;
  r->b = dalloc(cap);
  dr_next(r);
}

static void dev_record(uint64_t key, int type, const uint8_t *w) {
  if (key >= atomic_load(&ev_key)) return;
  lock(&evlk);
  if (key < atomic_load(&ev_key)) {
    ev_type = type;
    if (w) { memcpy(ev_rec, w, DWS); uint64_t g = key >> 1; memcpy(ev_rec + DWS, &g, 8); }
    atomic_store(&ev_key, key);
  }
  unlock(&evlk);
}

static void disk_fail(void) {
  if (!djon) return;
  djon = 0;
  if (dprobe) { dperr = 1; dpact = tl_actseq; }
  else if (dmerging) dev_record(dcur_key, 1, dcur_w);
  else {
    uint64_t k = demit ? dk : cur_succ;
    if (k > DKMAX) k = DKMAX;
    dev_record((((uint64_t)head_ix << 24 | k) << 1) | (uint64_t)(demit && tl_phase == PH_ACT), 0, NULL);
  }
  siglongjmp(djb, 1);
}

static void ddead(void) {
  if (!dprobe) dev_record(((uint64_t)head_ix << 24 | DKMAX) << 1, 0, NULL);
}

static void dspill(void) {
  uint64_t n = dbn;
  if (!n) return;
  dbn = 0;
  for (uint64_t i = 0; i < n; i++) dkva[i] = (dkv_t){dhash(dbuf + i * RS), i};
  dradix(dkva, dkvt, n);
  dsort_words(dkva, n, dbuf, RS);
  drun_t r;
  r.fd = dtmp();
  r.off[0] = 0;
  dw_t w;
  dw_init(&w, r.fd, RS);
  uint64_t cnt = 0, ph = 0;
  unsigned b = 0;
  const uint8_t *prev = NULL;
  for (uint64_t i = 0; i < n; i++) {
    const uint8_t *rec = dbuf + dkva[i].i * RS;
    uint64_t h = dkva[i].k;
    if (prev && h == ph && !memcmp(prev, rec, VS)) continue;
    unsigned bb = (unsigned)(h >> (64 - DKB));
    while (b < bb) r.off[++b] = cnt;
    dw_put(&w, rec, RS);
    cnt++;
    prev = rec;
    ph = h;
    atomic_fetch_add_explicit(&dblk[(dgen(rec) >> 24) >> 10], 1, memory_order_relaxed);
  }
  while (b < DK) r.off[++b] = cnt;
  dw_done(&w);
  dlive_add((int64_t)(cnt * RS));
  pthread_mutex_lock(&drun_mu);
  if (druns_n == druns_cap) {
    druns_cap = druns_cap ? druns_cap * 2 : 64;
    druns = realloc(druns, druns_cap * sizeof(drun_t));
    if (!druns) dio_fail("realloc");
  }
  druns[druns_n++] = r;
  pthread_mutex_unlock(&drun_mu);
}

static void dmax_eval(V *st, uint64_t lvl, uint64_t g, const uint8_t *w) {
  int64_t r[NMAX];
  tl_spec.maxv(st, r);
  for (int k = 0; k < NMAX; k++) {
    dmx_t *m = &dmx[k];
    if (m->set && r[k] < atomic_load_explicit(&m->v, memory_order_relaxed)) continue;
    lock(&dmxlk);
    int64_t v = atomic_load(&m->v);
    if (!m->set || r[k] > v || (r[k] == v && (lvl < m->lvl || (lvl == m->lvl && g < m->gen)))) {
      m->set = 1; atomic_store(&m->v, r[k]); m->lvl = lvl; m->gen = g;
      memcpy(m->w, w, DWS);
    }
    unlock(&dmxlk);
  }
}

static void dseg_event(void) {
  if (!dmerging || !djon) return;
  djon = 0;
  dev_record(dcur_key, 1, dcur_w);
  sigset_t m;
  sigemptyset(&m);
  sigaddset(&m, SIGSEGV);
  pthread_sigmask(SIG_UNBLOCK, &m, NULL);
  siglongjmp(djb, 1);
}

static __attribute__((noinline)) void dcheck(const uint8_t *w, uint64_t g) {
  if (sigsetjmp(djb, 0)) {
#ifdef TLAC_LAZY_FCN
    tl_keep_lazy = 0;
#endif
    tl_phase = PH_NONE; dmerging = 0; return;
  }
  dcur_key = g << 1;
  dcur_w = w;
  dmerging = 1;
  djon = 1;
  tl_transient_begin();
  V st[2 * NS];
  unpack((const uint32_t *)w, st);
  head_ix = g >> 24;
  int k = tl_spec.ninv ? PHC(PH_INV, st, tl_spec.inv(st)) : -1;
  if (k >= 0) dev_record(dcur_key, 1, w);
  else if (NMAX) dmax_eval(st, (uint64_t)dL + 1, g, w);
  djon = 0;
  dmerging = 0;
}

static int drange(uint64_t p) {
  int lo = 0, hi = dP - 1;
  while (lo < hi) {
    int m = (lo + hi + 1) / 2;
    if (drb[m] <= p) lo = m; else hi = m - 1;
  }
  return lo;
}

static void dst_flush(int r) {
  dst_t *s = &dstage[r];
  if (!s->n) return;
  uint64_t off = atomic_fetch_add(&drlen[r], s->n);
  dwrite(drfd[r], s->b, s->n, off);
  s->n = 0;
}

static void dnew(const uint8_t *cur, uint64_t g) {
  if ((++dnloc & 4095) == 0) tl_qs();
  if ((tl_spec.ninv || NMAX) && (g << 1) < atomic_load_explicit(&ev_key, memory_order_relaxed)) dcheck(cur + DWO, g);
  int r = drange(g >> 24);
  dst_t *s = &dstage[r];
  if (!s->b) s->b = dalloc(dstcap);
  if (s->n + RS > dstcap) dst_flush(r);
  memcpy(s->b + s->n, cur, DGO);
  memcpy(s->b + s->n + DGO, &g, 8);
  s->n += RS;
}

static int dheap_lt(dr_t *cs, int a, int b) { return dcmp(cs[a].h, cs[a].cur, cs[b].h, cs[b].cur) < 0; }
static void dheap_down(dr_t *cs, int *hp, int n, int i) {
  for (;;) {
    int l = 2 * i + 1, r = l + 1, m = i;
    if (l < n && dheap_lt(cs, hp[l], hp[m])) m = l;
    if (r < n && dheap_lt(cs, hp[r], hp[m])) m = r;
    if (m == i) return;
    int x = hp[i]; hp[i] = hp[m]; hp[m] = x;
    i = m;
  }
}

static void dmerge(unsigned b) {
  uint64_t R = druns_n;
  dr_t *cs = dalloc((R + 1) * sizeof(dr_t));
  int *hp = dalloc((R + 1) * sizeof(int));
  uint64_t recs = davail() / ((uint64_t)NT * (R + 2)) / RS;
  if (recs > (4u << 20) / RS) recs = (4u << 20) / RS;
  if (recs < 16) recs = 16;
  size_t cap = (size_t)recs * RS;
  int nh = 0;
  for (uint64_t i = 0; i < R; i++) {
    if (druns[i].off[b + 1] == druns[i].off[b]) continue;
    dr_init(&cs[nh], druns[i].fd, druns[i].off[b] * RS, druns[i].off[b + 1] * RS, RS, cap);
    hp[nh] = nh;
    nh++;
  }
  if (!nh) { free(cs); free(hp); return; }
  for (int i = nh / 2 - 1; i >= 0; i--) dheap_down(cs, hp, nh, i);
  int nc = nh;
  dr_t vr;
  dr_init(&vr, vfd[b], 0, vn[b] * VS, VS, (cap / RS) * VS);
  dw_t vw;
  dw_init(&vw, dtmp(), VS);
  uint64_t nv = 0, curb[(RS + 7) / 8];
  uint8_t *cur = (uint8_t *)curb;
  while (nh) {
    dr_t *c = &cs[hp[0]];
    uint64_t h = c->h, g = dgen(c->cur);
    memcpy(cur, c->cur, DGO);
    do {
      uint64_t g2 = dgen(c->cur);
      if (g2 < g) { g = g2; if (DWO) memcpy(cur, c->cur, DGO); }
      if (dr_next(c)) dheap_down(cs, hp, nh, 0);
      else { hp[0] = hp[--nh]; dheap_down(cs, hp, nh, 0); }
      c = nh ? &cs[hp[0]] : NULL;
    } while (c && c->h == h && !memcmp(c->cur, cur, VS));
    while (vr.cur && dcmp(vr.h, vr.cur, h, cur) < 0) { dw_put(&vw, vr.cur, VS); nv++; dr_next(&vr); }
    if (vr.cur && vr.h == h && !memcmp(vr.cur, cur, VS)) continue;
    dw_put(&vw, cur, VS);
    nv++;
    dnew(cur, g);
  }
  while (vr.cur) { dw_put(&vw, vr.cur, VS); nv++; dr_next(&vr); }
  dw_done(&vw);
  close(vfd[b]);
  dlive_add((int64_t)((nv - vn[b]) * VS));
  vfd[b] = vw.fd;
  vn[b] = nv;
  for (int i = 0; i < nc; i++) free(cs[i].b);
  free(vr.b);
  free(cs);
  free(hp);
}

static void drsort(int r) {
  uint64_t bytes = atomic_load(&drlen[r]), n = bytes / RS;
  if (!n) return;
  uint8_t *in = dalloc(bytes), *out = dalloc(bytes);
  dkv_t *a = dalloc(n * sizeof(dkv_t)), *t = dalloc(n * sizeof(dkv_t));
  dread(drfd[r], in, bytes, 0);
  for (uint64_t i = 0; i < n; i++) a[i] = (dkv_t){dgen(in + i * RS), i};
  dradix(a, t, n);
  for (uint64_t i = 0; i < n; i++) memcpy(out + i * RS, in + a[i].i * RS, RS);
  dwrite(flfd[dL + 1], out, bytes, droff[r] * RS);
  free(in); free(out); free(a); free(t);
}

static uint64_t dcount_lt(uint64_t E) {
  uint64_t c = 0, pe = E >> 25;
  size_t cap = ((1u << 20) / RS + 1) * RS;
  uint8_t *b = dalloc(cap);
  for (int r = 0; r < dP; r++) {
    uint64_t n = atomic_load(&drlen[r]);
    if (drb[r] > pe) break;
    if (r + 1 < dP && drb[r + 1] <= pe) { c += n / RS; continue; }
    for (uint64_t off = 0; off < n; off += cap) {
      size_t m = n - off < cap ? (size_t)(n - off) : cap;
      dread(drfd[r], b, m, off);
      for (size_t i = 0; i < m; i += RS) c += (dgen(b + i) << 1) < E;
    }
  }
  free(b);
  return c;
}

static __attribute__((noinline)) void dprobe_one(uint64_t p, const uint32_t *w) {
  if (sigsetjmp(djb, 0)) {
#ifdef TLAC_LAZY_FCN
    tl_keep_lazy = 0;
#endif
    tl_phase = PH_NONE; return;
  }
  djon = 1;
  expand(p, w);
  djon = 0;
}

static __thread jmp_buf dcjb;
static int dcmp_u64(const void *a, const void *b) { uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y; }
static void dcoll_nested(int code) { (void)code; longjmp(dcjb, 1); }

static int dvis_has(const uint8_t *w, uint64_t h) {
  unsigned b = (unsigned)(h >> (64 - DKB));
  uint64_t lo = 0, hi = vn[b], rb[(RS + 7) / 8];
  while (lo < hi) {
    uint64_t m = lo + (hi - lo) / 2;
    dread(vfd[b], rb, VS, m * VS);
    int c = dcmp(dhash((const uint8_t *)rb), (const uint8_t *)rb, h, w);
    if (!c) return 1;
    if (c < 0) lo = m + 1; else hi = m;
  }
  return 0;
}

static const uint32_t *dread_state(uint64_t p) {
  static __thread uint64_t *pb;
  free(pb);
  pb = dalloc(RS + 8);
  dread(flfd[dtl], pb, RS, p * RS);
  return (const uint32_t *)((const uint8_t *)pb + DWO);
}

static const uint32_t *dreplay_prep(uint64_t p) {
  static __thread uint64_t *pb;
  free(pb);
  pb = dalloc(RS + 8);
  dread(flfd[dtl], pb, RS, p * RS);
  uint64_t vk = dk, g0 = tstat[tid].gen;
  V cur[2 * NS], s1[2 * NS];
  dcn = 0;
  dcollect = 1;
  int sv = ocap;
  ocap = 2;
  tl_nested_hook = dcoll_nested;
  if (!setjmp(dcjb)) {
    tl_transient_begin();
    unpack((const uint32_t *)((const uint8_t *)pb + DWO), cur);
    memset(s1, 0xFF, (size_t)(2 * NS) * sizeof(V));
    cur_succ = 0;
    tl_aid = -1;
    tl_phase = PH_NEXT;
    tl_spec.next(cur, s1);
  }
#ifdef TLAC_LAZY_FCN
  else tl_keep_lazy = 0;
#endif
  tl_nested_hook = NULL;
  dcollect = 0;
  ocap = sv;
  tstat[tid].gen = g0;
  uint64_t n = 0;
  for (uint64_t i = 0; i < dcn; i++) { uint64_t k; memcpy(&k, dcw + i * RS + DGO, 8); if (k + 1 > n) n = k + 1; }
  free(dun);
  dun = dalloc(n + 1);
  memset(dun, 1, n + 1);
  dunn = n;
  uint64_t *ch = dalloc((dcn + 1) * 16), nc = 0;
  for (uint64_t i = 0; i < dcn; i++) {
    const uint8_t *r = dcw + i * RS;
    uint64_t k, h = dhash(r);
    memcpy(&k, r + DGO, 8);
    if (k == vk) { dun[k] = 0; continue; }
    if (!dvis_has(r, h)) continue;
    dun[k] = 0;
    ch[2 * nc] = h; ch[2 * nc + 1] = i; nc++;
  }
  if (nc) {
    qsort(ch, nc, 16, dcmp_u64);
    size_t cap = ((1u << 20) / RS + 1) * RS;
    uint8_t *b = dalloc(cap);
    for (int r = 0; r < dP; r++) {
      uint64_t len = atomic_load(&drlen[r]);
      for (uint64_t off = 0; off < len; off += cap) {
        size_t m = len - off < cap ? (size_t)(len - off) : cap;
        dread(drfd[r], b, m, off);
        for (size_t j = 0; j < m; j += RS) {
          uint64_t h = dhash(b + j), lo = 0, hi = nc;
          while (lo < hi) { uint64_t mid = (lo + hi) / 2; if (ch[2 * mid] < h) lo = mid + 1; else hi = mid; }
          for (uint64_t c = lo; c < nc && ch[2 * c] == h; c++) {
            const uint8_t *cw = dcw + ch[2 * c + 1] * RS;
            if (memcmp(cw, b + j, VS)) continue;
            uint64_t k;
            memcpy(&k, cw + DGO, 8);
            dun[k] = dgen(b + j) >= (p << 24 | k);
          }
        }
      }
    }
    free(b);
  }
  free(ch);
  return (const uint32_t *)((const uint8_t *)pb + DWO);
}

static _Noreturn void dreport(uint64_t E) {
  int t = ev_type;
  dshow = dprev + dcount_lt(t == 1 ? ((E >> 25) + 1) << 25 : E);
  in_search = 1;
  dtl = dL;
  uint64_t rb[(RS + 7) / 8];
  if (t == 1) {
    uint64_t g;
    memcpy(&g, ev_rec + DWS, 8);
    head_ix = g >> 24;
    V st[2 * NS];
    tl_transient_begin();
    unpack((const uint32_t *)ev_rec, st);
    dk = g & 0xFFFFFF;
    dshow = dprev + dcount_lt(E) + 1;
    int k = tl_spec.ninv ? PHC(PH_INV, st, tl_spec.inv(st)) : -1;
    if (k >= 0) {
      dread(flfd[dL], rb, RS, head_ix * RS);
      dprobe = 1;
      dperr = 0;
      dvk = g & 0xFFFFFF;
      dvact = UINT32_MAX;
      dprobe_one(head_ix, (const uint32_t *)((const uint8_t *)rb + DWO));
      dprobe = 0;
      head_ix = g >> 24;
      tl_transient_begin();
      unpack((const uint32_t *)ev_rec, st);
      if (dperr && dpact == dvact) trunc_ix = head_ix;
      violated_inv(k, (int64_t)head_ix, st);
    }
    if (NMAX) { int64_t r[NMAX]; tl_spec.maxv(st, r); }
  } else {
    uint64_t p = E >> 25;
    dread(flfd[dL], rb, RS, p * RS);
    dimm = 1;
    expand(p, (const uint32_t *)((const uint8_t *)rb + DWO));
  }
  tl_fail(75, "TLAC_DISK: a violation found on disk did not reproduce");
}

static void dprint_trace(int64_t last, const V *extra) {
  uint32_t *ws = dalloc((size_t)(dtl + 1) * DWS);
  uint64_t pos = (uint64_t)last, rb[(RS + 7) / 8];
  for (int l = dtl; l >= 0; l--) {
    dread(flfd[l], rb, RS, pos * RS);
    memcpy(ws + (size_t)l * DW, (const uint8_t *)rb + DWO, DWS);
    pos = dgen((const uint8_t *)rb) >> 24;
  }
  for (int l = 0; l <= dtl; l++) print_packed(l + 1, ws + (size_t)l * DW, l == 0);
  if (extra) print_state(dtl + 2, extra, 0);
  free(ws);
}

static void dmax_print(void) {
  for (int k = 0; k < NMAX; k++) {
    dmx_t *m = &dmx[k];
    if (!m->set) continue;
    printf("Maximum of %s: %d%s\n", tl_spec.maxnames[k], (int)atomic_load(&m->v), bfsdone ? "" : " (lower bound)");
    if (!m->lvl) { print_packed(1, m->w, 1); continue; }
    V st[2 * NS];
    unpack(m->w, st);
    dtl = (int)m->lvl - 1;
    dprint_trace((int64_t)(m->gen >> 24), st);
  }
}

static void dfinish(void) {
  unsigned long hwm = 0;
  char ln[256];
  FILE *f = fopen("/proc/self/status", "r");
  if (f) { while (fgets(ln, sizeof ln, f)) if (sscanf(ln, "VmHWM: %lu", &hwm) == 1) break; fclose(f); }
  printf("Disk: peak %llu MB, written %llu MB, read %llu MB, peak RSS %lu MB\n", (unsigned long long)(atomic_load(&dpeak) >> 20),
         (unsigned long long)(atomic_load(&dwr) >> 20), (unsigned long long)(atomic_load(&drd) >> 20), hwm >> 10);
}

static void dterm(void) {
  if (atomic_exchange(&dtermed, 1)) { tl_offline(); for (;;) pause(); }
  printf("Terminated.\n");
  finish(143);
}

static void dvalcheck(void) {
  if (atomic_fetch_add(&dvchk, 1) & 15) return;
  uint64_t v = tl_val_bytes();
  if (v <= DMEM / 4 * 3 || v <= (256ull << 20)) return;
  if (atomic_exchange(&dtermed, 1)) { tl_offline(); for (;;) pause(); }
  printf("TLAC_DISK: interned values need %llu MB, over three quarters of TLAC_DISK_MEM (%llu MB); disk mode keeps values in memory\n",
         (unsigned long long)(v >> 20), (unsigned long long)(DMEM >> 20));
  finish(75);
}

static __attribute__((noinline)) void dexp_one(uint64_t i, const uint32_t *w) {
  if (sigsetjmp(djb, 0)) {
#ifdef TLAC_LAZY_FCN
    tl_keep_lazy = 0;
#endif
    tl_phase = PH_NONE; demit = 0; return;
  }
  djon = 1;
  expand(i, w);
  djon = 0;
}

static void dset_blim(void) {
  uint64_t b = davail() / (uint64_t)NT / (RS + 2 * sizeof(dkv_t));
  dblim = b < 64 ? 64 : b > dbcap0 ? dbcap0 : b;
}

static void dlevel_alloc(uint64_t n) {
  uint64_t nb = (n >> 10) + 1;
  free((void *)dblk);
  dblk = calloc(nb, sizeof(uint64_t));
  if (!dblk) dio_fail("calloc");
  if (n >= (1ull << 39)) tl_fail(75, "TLAC_DISK: more than 2^39 states in one level");
}

static void dpush_level(int fd, uint64_t n) {
  if (nlev == flcap) {
    flcap = flcap ? flcap * 2 : 64;
    flfd = realloc(flfd, (size_t)flcap * sizeof(int));
    fln = realloc(fln, (size_t)flcap * sizeof(uint64_t));
    if (!flfd || !fln) dio_fail("realloc");
  }
  flfd[nlev] = fd;
  fln[nlev++] = n;
}

static void dsetup_ranges(void) {
  uint64_t nL = fln[dL], nb = (nL >> 10) + 1;
  uint64_t avail = davail();
  uint64_t T = avail / ((uint64_t)NT * (2 * RS + 2 * sizeof(dkv_t)));
  if (T < 256) T = 256;
  free(drb);
  drb = dalloc((nb + 2) * sizeof(uint64_t));
  dP = 0;
  drb[0] = 0;
  uint64_t acc = 0;
  for (uint64_t j = 0; j < nb; j++) {
    acc += atomic_load(&dblk[j]);
    if (acc >= T && j + 1 < nb) { drb[++dP] = (j + 1) << 10; acc = 0; }
  }
  dP++;
  drfd = realloc(drfd, (size_t)dP * sizeof(int));
  free((void *)drlen);
  drlen = calloc((size_t)dP, sizeof(uint64_t));
  droff = realloc(droff, (size_t)dP * sizeof(uint64_t));
  if (!drfd || !drlen || !droff) dio_fail("alloc");
  for (int r = 0; r < dP; r++) drfd[r] = dtmp();
  uint64_t c = avail / (8 * (uint64_t)NT * (uint64_t)dP);
  if (c < 64 * RS) c = 64 * RS;
  if (c > (1u << 20)) c = 1u << 20;
  dstcap = (size_t)(c / RS) * RS;
  atomic_store(&dbk, 0);
  atomic_store(&dnew_n, 0);
}

static void dlevel_end(void) {
  uint64_t E = atomic_load(&ev_key), nn = atomic_load(&dnew_n);
  if (E != UINT64_MAX) dreport(E);
  uint64_t tot = 0;
  for (int r = 0; r < dP; r++) { droff[r] = tot; tot += atomic_load(&drlen[r]) / RS; dlive_add((int64_t)atomic_load(&drlen[r])); }
  if (tot != nn) tl_fail(75, "TLAC_DISK: lost states");
  if (!nn) { ddone = 1; dqueue = 0; return; }
  dpush_level(dtmp(), nn);
  dlive_add((int64_t)(nn * RS));
  atomic_store(&drk, 0);
}

static void dlevel_next(void) {
  for (uint64_t i = 0; i < druns_n; i++) { close(druns[i].fd); dlive_add(-(int64_t)(druns[i].off[DK] * RS)); }
  druns_n = 0;
  for (int r = 0; r < dP; r++) { close(drfd[r]); dlive_add(-(int64_t)atomic_load(&drlen[r])); }
  dprev += fln[dL + 1];
  dshow = dprev;
  dL++;
  dqueue = fln[dL];
  dlevel_alloc(fln[dL]);
  dset_blim();
  atomic_store(&dnext, 0);
  double t = elapsed();
  if (t - last_progress >= 60) {
    last_progress = t;
    printf("Progress: ");
    stats_line();
    fflush(stdout);
  }
}

static int dbar(void) { return pthread_barrier_wait(&bar) == PTHREAD_BARRIER_SERIAL_THREAD; }

static void drelease(void) {
  madvise(dbuf, dbcap * RS, MADV_DONTNEED);
  madvise(dkva, dbcap * sizeof(dkv_t), MADV_DONTNEED);
  madvise(dkvt, dbcap * sizeof(dkv_t), MADV_DONTNEED);
}

static void *dworker(void *arg) {
  tid = (int)(intptr_t)arg;
  if (tid) stack_guard();
  dsearch = 1;
  tl_thread_init();
  ocap = 2;
  dbcap = dbcap0;
  dbuf = dmap(dbcap * RS);
  dkva = dmap(dbcap * sizeof(dkv_t));
  dkvt = dmap(dbcap * sizeof(dkv_t));
  drbuf = dalloc((size_t)DCH * RS);
#ifndef TLAC_NOFAST
  if (!tl_spec.view && (tl_spec.nsym || ALL_TYPED)) {
    if (NW == 1) { rflt1 = dalloc(RFLT_N * 4); rflt_on = 1; }
    else if (NW == 2) { rflt2 = dalloc(RFLT_N * 8); rflt_on = 1; }
    else if (NW >= 1 && NW <= 4) { rflt4 = dalloc(RFLT4_N * 16); rflt_on = 1; }
  }
#endif
  for (;;) {
    uint64_t nL = fln[dL];
    int fd = flfd[dL];
    for (;;) {
      uint64_t c = atomic_fetch_add(&dnext, DCH);
      if (c >= nL) break;
      tl_qs();
      if (term) dterm();
      dvalcheck();
      if (c > atomic_load(&ev_key) >> 25) continue;
      uint64_t e = c + DCH < nL ? c + DCH : nL;
      dread(fd, drbuf, (size_t)(e - c) * RS, c * RS);
      for (uint64_t i = c; i < e; i++) {
        const uint8_t *rec = drbuf + (i - c) * RS;
        if (dgen(rec) == DHOLE) continue;
        if (i > atomic_load_explicit(&ev_key, memory_order_relaxed) >> 25) break;
        dexp_one(i, (const uint32_t *)(rec + DWO));
      }
    }
    dspill();
    drelease();
    tl_offline();
    if (dbar()) dsetup_ranges();
    dbar();
    dstage = calloc((size_t)dP, sizeof(dst_t));
    if (!dstage) dio_fail("calloc");
    dnloc = 0;
    uint64_t n0 = 0;
    for (;;) {
      uint64_t b = atomic_fetch_add(&dbk, 1);
      if (b >= DK) break;
      tl_qs();
      if (term) dterm();
      uint64_t before = dnloc;
      dmerge((unsigned)b);
      n0 += dnloc - before;
    }
    for (int r = 0; r < dP; r++) { dst_flush(r); free(dstage[r].b); }
    free(dstage);
    atomic_fetch_add(&dnew_n, n0);
    tl_offline();
    if (dbar()) dlevel_end();
    dbar();
    if (ddone) break;
    for (;;) {
      uint64_t r = atomic_fetch_add(&drk, 1);
      if (r >= (uint64_t)dP) break;
      if (term) dterm();
      drsort((int)r);
    }
    tl_offline();
    if (dbar()) dlevel_next();
    dbar();
  }
  return NULL;
}

static void dinit(void) {
  DISK = 1;
  tl_flush_hook = disk_fail;
  DW = NW ? NW : 1;
  DWS = (size_t)DW * 4;
  if (tl_spec.view) { DKW = 1; VS = 4; DWO = 4; DGO = 4 + DWS; RS = DGO + 8; }
  else { DKW = DW; VS = DWS; DWO = 0; DGO = DWS; RS = DWS + 8; }
  ev_rec = dalloc(DWS + 8);
  dbcap0 = DMEM / (uint64_t)NT / (RS + 2 * sizeof(dkv_t));
  if (dbcap0 < 64) dbcap0 = 64;
  dset_blim();
  uint64_t n = ninit, k = 0;
  int fd = dtmp();
  dw_t w;
  dw_init(&w, fd, RS);
  uint64_t rb[(RS + 7) / 8];
  uint8_t *vw = dalloc(n * VS + 8);
  memset(rb, 0, sizeof rb);
  for (uint64_t i = 0; i < n; i++) {
    uint64_t g = parent[i] == HOLE ? DHOLE : DROOT;
    if (DWO) memcpy(rb, &views[i], 4);
    if (NW) memcpy((uint8_t *)rb + DWO, states + i * NW, DWS);
    memcpy((uint8_t *)rb + DGO, &g, 8);
    dw_put(&w, rb, RS);
    if (g != DHOLE) memcpy(vw + k++ * VS, rb, VS);
  }
  dw_done(&w);
  dpush_level(fd, n);
  dlive_add((int64_t)(n * RS));
  dkv_t *a = dalloc(k * sizeof(dkv_t) + 16), *t = dalloc(k * sizeof(dkv_t) + 16);
  for (uint64_t i = 0; i < k; i++) a[i] = (dkv_t){dhash(vw + i * VS), i};
  dradix(a, t, k);
  dsort_words(a, k, vw, VS);
  uint64_t i = 0;
  for (unsigned b = 0; b < DK; b++) {
    dw_t bw;
    dw_init(&bw, dtmp(), VS);
    uint64_t c = 0;
    while (i < k && (unsigned)(a[i].k >> (64 - DKB)) == b) { dw_put(&bw, vw + a[i].i * VS, VS); i++; c++; }
    dw_done(&bw);
    vfd[b] = bw.fd;
    vn[b] = c;
  }
  dlive_add((int64_t)(k * VS));
  free(a); free(t); free(vw);
  dprev = dshow = k;
  dqueue = n;
  dlevel_alloc(n);
  if (NMAX) {
    dmx = calloc((size_t)NMAX, sizeof(dmx_t));
    if (!dmx) dio_fail("calloc");
    for (int j = 0; j < NMAX; j++) {
      dmx[j].w = dalloc(DWS);
      memset(dmx[j].w, 0, DWS);
      uint64_t b = atomic_load(&mx[j].best);
      if (!b) continue;
      dmx[j].set = 1;
      atomic_store(&dmx[j].v, (int32_t)((uint32_t)(b >> 32) ^ 0x80000000u));
      dmx[j].lvl = 0;
      dmx[j].gen = (uint64_t)mx[j].ref;
      if (NW) memcpy(dmx[j].w, states + (uint64_t)mx[j].ref * NW, DWS);
    }
  }
}

static void disk_emit(V *s0, V *s1, int chk) {
  tstat[tid].gen++;
  uint64_t k = cur_succ++;
  if (dprobe) { if (k == dvk) dvact = tl_actseq; return; }
  if (k >= DKMAX) tl_fail(75, "TLAC_DISK: a state has more than %llu successors", (unsigned long long)(DKMAX - 1));
  uint64_t g = (uint64_t)head_ix << 24 | k, key = g << 1;
  if (dcollect) {
    if (chk) for (int i = 0; i < NS; i++) if (s1[i] == VNONE) return;
  } else {
    if (!dimm && key >= atomic_load_explicit(&ev_key, memory_order_relaxed)) return;
    dk = k;
  }
  demit = 1;
  if (chk) for (int i = 0; i < NS; i++) if (s1[i] == VNONE) unassigned_fail(s1);
  if (tl_spec.cons) {
    uint64_t m = TL_MARK();
    if (!cons_ph(s1) || !acons_ph(s0, s1)) {
      if (dcollect) goto rel;
      for (int i = 0; i < NS; i++) if (s1[i] == VOOT) { if (dimm) outside(s1, 0); dev_record(key, 0, NULL); goto rel; }
      int kk = PHC(PH_INV, s1, tl_spec.inv(s1));
      if (kk >= 0) { if (dimm) violated_inv(kk, (int64_t)head_ix, s1); dev_record(key, 0, NULL); goto rel; }
      kk = PHC(PH_ACT, s1, tl_spec.act(s0, s1));
      if (kk >= 0) { if (dimm) violated_act(kk, (int64_t)head_ix, s1); dev_record(key | 1, 0, NULL); }
    rel:
      TL_REL0(m);
      demit = 0;
      return;
    }
    TL_REL0(m);
  }
  V psb[NS], tmp[NS];
  V *ps = s1;
  uint32_t w[NW ? NW : 1];
  w[0] = 0;
  if (!ALL_TYPED) {
    ps = psb;
    if (tl_spec.typed) {
      memcpy(psb, s1, (size_t)NS * sizeof(V));
      for (int k = 0; k < n_untyped; k++) { int i = untyped_ix[k]; if (psb[i] != VOOT) psb[i] = tl_persist(psb[i]); }
    } else {
      for (int i = 0; i < NS; i++) psb[i] = tl_persist(s1[i]);
    }
  }
  int ok = 1;
  if (tl_spec.canon_pack) ok = tl_spec.canon_pack(ps, w);
  else {
    if (!tl_spec.nsym || tl_spec.pack) ok = pack(ps, w);
    if (ok && tl_spec.nsym) {
      int sv = tl_transient;
      tl_transient = 0;
      memcpy(tmp, ps, (size_t)NS * sizeof(V));
      tl_spec.canon(tmp);
      tl_transient = sv;
      pack(tmp, w);
    }
  }
  if (!ok) {
    if (dcollect) { demit = 0; return; }
    if (dimm) outside(s1, 0);
    dev_record(key, 0, NULL);
    demit = 0;
    return;
  }
  V vw = 0;
  if (tl_spec.view) {
    uint64_t vm = TL_MARK();
    vw = tl_persist(v_norm(PHC(PH_ACT, ps, tl_spec.view(ps))));
    TL_REL0(vm);
  }
  if (dcollect) {
    if (dcn == dccap) { dccap = dccap ? dccap * 2 : 64; dcw = realloc(dcw, dccap * RS); if (!dcw) dio_fail("realloc"); }
    if (DWO) memcpy(dcw + dcn * RS, &vw, 4);
    memcpy(dcw + dcn * RS + DWO, w, DWS);
    memcpy(dcw + dcn * RS + DGO, &k, 8);
    dcn++;
    demit = 0;
    return;
  }
  if (!dimm && !(rflt_on && rflt_hit(w, shash(w)))) {
    if (dbn >= dblim) dspill();
    uint8_t *r = dbuf + dbn * RS;
    if (DWO) memcpy(r, &vw, 4);
    memcpy(r + DWO, w, DWS);
    memcpy(r + DGO, &g, 8);
    dbn++;
  }
  if (tl_spec.nact) {
    uint64_t m = TL_MARK();
    int kk = PHC(PH_ACT, s1, tl_spec.act(s0, s1));
    if (kk >= 0) { if (dimm) violated_act(kk, (int64_t)head_ix, s1); dev_record(key | 1, 0, NULL); }
    TL_REL0(m);
  }
  demit = 0;
}

int main(void) {
  clock_gettime(CLOCK_MONOTONIC, &t0);
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  const char *e = getenv("TLAC_THREADS");
  NT = e && atoi(e) > 0 ? atoi(e) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (NT < 1) NT = 1;
  tstat = aligned_alloc(64, (size_t)NT * sizeof(tstat_t));
  memset(tstat, 0, (size_t)NT * sizeof(tstat_t));
#ifdef TLAC_STATS
  act_stats_init(NT);
#endif
  tl_rt_init();
  {
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_segv;
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigaction(SIGSEGV, &sa, NULL);
    stack_guard();
  }
  oracle_start();
#ifdef TLAC_DUMP_DOT
  dot_open();
#endif
  states = reserve((size_t)1 << 39);
  parent = reserve((size_t)1 << 34);
  if (tl_spec.view) views = reserve((size_t)1 << 34);
  tl_error_hook = on_error;
  tl_flush_hook = on_fail;
#ifdef TLAC_DUMP_DOT
  BATCH = !LIVE && !dot_fp && !tl_spec.view;
#else
  BATCH = !LIVE && !tl_spec.view;
#endif
  bflush_fn = NW == 2 ? bflush_2 : NW == 4 ? bflush_4 : NW == 3 ? bflush_3 : NW == 1 ? bflush_1 : bflush_g;
  CHUNK_IX = LIVE ? 1 : 64;
  if (LIVE) {
    GB0 = tl_spec.nfair + 3 * tl_spec.nlive;
    if (tl_spec.glive) { GSP = tl_spec.glive->nsp; GAP = tl_spec.glive->nap; }
    SW = (GB0 + GSP + GAP + 63) / 64;
    if (!SW) SW = 1;
    ES = 1 + (tl_spec.nfair + GAP + 31) / 32;
    sbits = reserve((size_t)SW << 35);
    ipend = reserve((size_t)1 << 29);
    tl_liveinit_hook = liveinit_fail;
    eix = reserve((size_t)1 << 35);
    elogs = calloc((size_t)NT, sizeof(elog_t));
  }
  NMAX = tl_spec.nmax;
  const char *dd = getenv("TLAC_DISK");
  if (dd && *dd) {
#ifdef TLAC_DUMP_DOT
    if (dot_fp) { printf("TLAC_DISK refused: TLAC_DUMP_DOT needs the in-memory state table\n"); fflush(stdout); _exit(4); }
#endif
    const char *why = LIVE ? "temporal properties" : getenv("TLAC_ORACLE") && *getenv("TLAC_ORACLE") ? "TLAC_ORACLE" : NULL;
    if (why) { printf("TLAC_DISK refused: %s need the in-memory state table\n", why); fflush(stdout); _exit(4); }
    const char *dm = getenv("TLAC_DISK_MEM");
    DMEM = (uint64_t)((dm && *dm ? atof(dm) : 4.0) * 1e9);
    if (DMEM < (1u << 20)) DMEM = 1u << 20;
    ddir = dd;
    close(dtmp());
  }
  if (NMAX) {
    mx = calloc((size_t)NMAX, sizeof(max_t));
    if (!mx) { perror("calloc"); exit(75); }
  }
  tl_spec.consts();
  if (tl_spec.typed) {
    untyped_ix = malloc((size_t)(NS ? NS : 1) * sizeof(int));
    if (!untyped_ix) { perror("malloc"); exit(75); }
    for (int i = 0; i < NS; i++) if (!tl_spec.typed[i]) untyped_ix[n_untyped++] = i;
    ALL_TYPED = (n_untyped == 0);
  }
  V s0[2 * NS];
  tl_unassigned(s0, NS);
  tl_spec.init(s0);
  close_chunk();
  ninit = atomic_load(&nalloc);
  if (lreplay) finish(0);
  printf("Finished computing initial states: %llu distinct states generated.\n", (unsigned long long)distinct());
  if (tl_spec.noact && ninit) tl_oskip = 1, tl_fail(75, tl_msgs[TL_MSG_NO_NEXT]);
  lvl_lo = 0;
  lvl_hi = ninit;
  lvl_chunk = calc_chunk(lvl_hi - lvl_lo);
  atomic_store(&next_ix, 0);
  pthread_barrier_init(&bar, NULL, (unsigned)NT);
  if (NMAX || ddir || getenv("TLAC_MEMSTATS")) { signal(SIGTERM, on_term); signal(SIGINT, on_term); }
  pthread_t *th = calloc((size_t)NT, sizeof(pthread_t));
  if (ddir) {
    dinit();
    for (int i = 1; i < NT; i++) pthread_create(&th[i], NULL, dworker, (void *)(intptr_t)i);
    dworker((void *)(intptr_t)0);
    for (int i = 1; i < NT; i++) pthread_join(th[i], NULL);
    bfsdone = 1;
    if (NMAX) max_print();
    printf("%s", tl_msgs[TL_MSG_SUCCESS]);
    finish(0);
  }
  for (int i = 1; i < NT; i++) pthread_create(&th[i], NULL, worker, (void *)(intptr_t)i);
  worker((void *)(intptr_t)0);
  for (int i = 1; i < NT; i++) pthread_join(th[i], NULL);
#ifdef TLAC_DUMP_DOT
  dot_close(1);
#endif
  tl_qs();
  in_search = 0;
  bfsdone = 1;
  if (NMAX) max_print();
  if (LIVE) live_check();
  printf("%s", tl_msgs[TL_MSG_SUCCESS]);
  finish(0);
}
