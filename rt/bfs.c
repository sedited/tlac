#define _GNU_SOURCE
#include "tlac.h"
#include <math.h>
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
#include <poll.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#if (defined(__AVX512F__) || defined(__AVX2__) || defined(__SSE2__)) && !defined(TLAC_NO_SIMD)
#include <immintrin.h>
#endif

#define NV (tl_spec.nvars)
#define NS (tl_spec.nslots)
#define NW (tl_spec.nwords)
#define LIVE (tl_spec.glive != NULL)
static int NT;
static uint32_t *states;
static uint32_t *parent;
static V *views;
static _Atomic uint64_t nalloc __attribute__((aligned(64)));
static uint64_t lvl_lo, lvl_hi;
static _Atomic uint64_t next_ix __attribute__((aligned(64)));
static int done;
static volatile sig_atomic_t term;
static volatile sig_atomic_t analyzing;
enum { STOP_NONE, STOP_TERM, STOP_STATES, STOP_DEPTH, STOP_TIMEOUT };
static atomic_int early_stop;
static uint64_t max_states;
static uint64_t max_depth;
static uint64_t lvl_depth;
static double timeout_sec;
static int has_limits;
static pthread_barrier_t bar;
static struct timespec t0;
static double last_progress;
#define NSHARD 2048u
static uint64_t lvl_chunk;
#define VB_SLOTS 12u
typedef struct {
  _Atomic uint64_t c0;
  _Atomic uint64_t c1;
  _Atomic uint32_t tab[VB_SLOTS];
} __attribute__((aligned(64))) vbucket_t;
_Static_assert(sizeof(vbucket_t) == 64, "vbucket_t must be 64B");
typedef struct {
  uint64_t nb;
  uint64_t cap;
  vbucket_t *b;
} vtab_t;
#define FPB_SLOTS 4u
typedef struct {
  _Atomic uint64_t h0[FPB_SLOTS];
  _Atomic uint64_t h1[FPB_SLOTS];
} __attribute__((aligned(64))) fpbucket_t;
_Static_assert(sizeof(fpbucket_t) == 64, "fpbucket_t must be 64B");
typedef struct {
  uint64_t nb;
  uint64_t cap;
  fpbucket_t *b;
} fptab_t;
typedef struct { atomic_int lk; uint64_t cnt; } __attribute__((aligned(64))) shard_t;
static _Atomic(vtab_t *) vtabs[NSHARD];
static _Atomic(fptab_t *) fp_vtabs[NSHARD];
static shard_t shards[NSHARD];
typedef struct { _Atomic uint64_t gen, nnew; } __attribute__((aligned(64))) tstat_t;
static tstat_t *tstat;
static inline void tstat_add(_Atomic uint64_t *p, uint64_t d) {
  atomic_store_explicit(p, atomic_load_explicit(p, memory_order_relaxed) + d, memory_order_relaxed);
}
static inline void tstat_sub(_Atomic uint64_t *p, uint64_t d) {
  atomic_store_explicit(p, atomic_load_explicit(p, memory_order_relaxed) - d, memory_order_relaxed);
}
static inline uint64_t tstat_get(const _Atomic uint64_t *p) {
  return atomic_load_explicit((_Atomic uint64_t *)p, memory_order_relaxed);
}
static inline void tstat_set(_Atomic uint64_t *p, uint64_t v) {
  atomic_store_explicit(p, v, memory_order_relaxed);
}
static int FP_MODE, fp_notrace;
static uint32_t *fp_buf[2];
static uint64_t *fp_valid_buf[2];
static uint64_t *fp_tr_buf;
static uint32_t *fp_init_states;
static int fp_cur;
static uint64_t fp_cur_alloc;
static uint64_t fp_prev_distinct;
static int fp_tr_fd = -1;
static uint64_t *fp_lvl_off;
static size_t fp_lvl_cap;
static uint64_t fp_tr_recs;
static int fp_flushed_lvl;
typedef struct { int set; int32_t val; int lvl; int64_t ref; uint32_t *w; } fp_max_t;
static fp_max_t *fp_mx;
static __thread int tid;
static __thread uint64_t ch_cur, ch_end;
static uint64_t CHUNK_IX;
#define HOLE 0xFFFFFFFEu
#define BK 64
#define RFLT_N 2048u
#define RFLT_M (RFLT_N - 1u)
#define RFLT4_N 1024u
#define RFLT4_M (RFLT4_N - 1u)
#define RFLT_W_N 1024u
#define RFLT_W_S 512u
static int BATCH;
static __thread uint32_t *bw, *bpr, *bact, *bsucc, bn, vact, trunc_act;
static __thread uint64_t *bh, *bh1;
static __thread const uint64_t *fp_rlate_h0, *fp_rlate_h1;
static __thread jmp_buf fp_rjb;
static __thread uint64_t fp_want_k;
static __thread uint32_t *fp_got_w;
static __thread int fp_got_ok;
static __thread int fp_replaying;
static void fp_print_trace(int64_t last, int last_lvl, const V *extra_slots, const V *extra_vars);
static void fp_max_eval(const V *s, int64_t ix, int lvl, const uint32_t *w);
static void fp_max_print(void);
static void fp_emit(V *s0, V *s1, int chk);
static void fp_replay_emit(V *s0, V *s1, int chk);
static void fp_close_chunk(void);
static int64_t fp_insert_init(const uint32_t *s, int *isnew);
static int fp_insert_only(uint64_t h0, uint64_t h1);
static void (*fp_bflush_fn)(void);
static inline void fp_bflush(void) { fp_bflush_fn(); }
static void *fp_worker(void *arg);
static __thread uint32_t *rflt1;
static __thread uint64_t *rflt2;
static __thread uint32_t *rflt4;
static __thread uint64_t *rflt_wh;
static __thread uint32_t *rflt_ww;
static __thread uint32_t rflt_wm;
static __thread uint64_t rflt_v[RFLT_N / 64u];
static __thread int rflt_on;
static __thread uint64_t head_ix;
static __thread uint64_t cur_succ;
static __thread int in_search, dsearch;
static __thread int no_trunc;
static __thread uint64_t trunc_ix = UINT64_MAX;
static int SW, ES, GSP, GAP;
static uint64_t ninit, *sbits, *eix;
typedef struct { uint32_t *p; uint64_t n, cap; } elog_t;
static elog_t *elogs;
static __thread uint64_t cur_rec;
static _Atomic uint64_t *ipend;
static __thread uint32_t *nsuc;
static __thread uint64_t nsn, nscap;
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
static void dprint_trace_vars(int64_t last, const V *extra_vars);
static void dmax_print(void);
static void disk_emit(V *s0, V *s1, int chk);
static void dfinish(void);
static __thread const uint64_t *rlate;
static __thread uint32_t rnlate;
static __thread unsigned char rseen[BK];
static __thread int init_replaying;
static int act_trunc_vars(int64_t from, const V *want_vars);
static int act_trunc_persist(int64_t from, const V *to, V *out_vars, int *out_ok);
static __thread jmp_buf rjb;
static __thread uint8_t *dun;
static __thread uint64_t dunn, dk;
static const uint32_t *dreplay_prep(uint64_t p);
static const uint32_t *dread_state(uint64_t p);
static void dread_parent(uint64_t p, V *s);
static void dseg_event(void);
static void replay_emit(V *s0, V *s1, int chk);
static void ap_emit(V *s1, int chk);
static inline int cons_ph(V *s1);
static inline int acons_ph(V *s0, V *s1);
static __thread sigjmp_buf so_jb;
static __thread int so_armed;
static void oracle_abort(void);
#ifdef TLAC_ORACLE
static void oracle_check_pack(const V *s, const uint32_t *w);
static void oracle_check_canon_pack(const V *ps, const uint32_t *w);
#endif

#if defined(TLAC_STATS) || defined(TLAC_DUMP_DOT) || defined(TLAC_WORK)
__thread int tl_act_id = -1;
#endif
#ifdef TLAC_WORK
static void work_init(int nt);
static void work_record_edge(uint32_t src, uint32_t dst, V *s0, V *s1, int act_id);
static void work_analyze(int truncated);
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
  if (sh->cnt >= (1u << 24)) { obs_unlock(&sh->lk); tl_fail(75 | TL_LOCAL, "obs state table full"); }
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
  if (nw >= 8) {
#if defined(__AVX512DQ__) && defined(__AVX512VL__) && !defined(TLAC_NO_SIMD)
    __m256i vh = _mm256_set_epi64x((long long)0x94d049bb133111ebull, (long long)0xbf58476d1ce4e5b9ull,
                                   (long long)0x9e3779b97f4a7c15ull, (long long)0x84222325cbf29ce4ull);
    const __m256i vm = _mm256_set_epi64x((long long)0xff51afd7ed558ccdull, (long long)0x94d049bb133111ebull,
                                         (long long)0xbf58476d1ce4e5b9ull, (long long)0x9e3779b97f4a7c15ull);
    for (; i + 7 < nw; i += 8) {
      __m256i vw = _mm256_loadu_si256((const __m256i *)(s + i));
      vh = _mm256_mullo_epi64(_mm256_xor_si256(vh, vw), vm);
      vh = _mm256_xor_si256(vh, _mm256_srli_epi64(vh, 31));
    }
    uint64_t t[4];
    _mm256_storeu_si256((__m256i *)t, vh);
    h = (t[0] ^ (t[1] * 0xc4ceb9fe1a85ec53ull)) ^ ((t[2] * 0x9e3779b97f4a7c15ull) ^ (t[3] * 0xbf58476d1ce4e5b9ull));
#else
    uint64_t h0 = h, h1 = 0x9e3779b97f4a7c15ull, h2 = 0xbf58476d1ce4e5b9ull, h3 = 0x94d049bb133111ebull;
    for (; i + 7 < nw; i += 8) {
      uint64_t w0, w1, w2, w3;
      memcpy(&w0, s + i, 8);
      memcpy(&w1, s + i + 2, 8);
      memcpy(&w2, s + i + 4, 8);
      memcpy(&w3, s + i + 6, 8);
      h0 = (h0 ^ w0) * 0x9e3779b97f4a7c15ull; h0 ^= h0 >> 31;
      h1 = (h1 ^ w1) * 0xbf58476d1ce4e5b9ull; h1 ^= h1 >> 31;
      h2 = (h2 ^ w2) * 0x94d049bb133111ebull; h2 ^= h2 >> 31;
      h3 = (h3 ^ w3) * 0xff51afd7ed558ccdull; h3 ^= h3 >> 31;
    }
    h = (h0 ^ (h1 * 0xc4ceb9fe1a85ec53ull)) ^ ((h2 * 0x9e3779b97f4a7c15ull) ^ (h3 * 0xbf58476d1ce4e5b9ull));
#endif
  }
  for (; i + 1 < nw; i += 2) {
    uint64_t w;
    memcpy(&w, s + i, 8);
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

static inline __attribute__((always_inline)) void shash128_fp(const uint32_t *s, int nw, uint64_t *h0_out, uint64_t *h1_out) {
  const uint64_t S0 = 0x84222325cbf29ce4ull;
  const uint64_t S1 = 0x2d358dccaa6c78a5ull;
  const uint64_t K0 = 0x9e3779b97f4a7c15ull;
  const uint64_t K1 = 0xbf58476d1ce4e5b9ull;
  const uint64_t K2 = 0x94d049bb133111ebull;
  const uint64_t K3 = 0xff51afd7ed558ccdull;
  const uint64_t K4 = 0xc4ceb9fe1a85ec53ull;
  if (nw == 0) {
    *h0_out = S0 | 1ull;
    *h1_out = S1;
    return;
  }
  if (nw == 1) {
    uint64_t x = s[0];
    *h0_out = mix64(x ^ S0) | 1ull;
    *h1_out = mix64((x ^ S1) * K0);
    return;
  }
  if (nw == 2) {
    uint64_t x;
    memcpy(&x, s, 8);
    *h0_out = mix64(x ^ S0) | 1ull;
    *h1_out = mix64((x * K0) ^ S1);
    return;
  }
  if (nw <= 4) {
    uint64_t x0, x1;
    memcpy(&x0, s, 8);
    if (nw == 4) memcpy(&x1, s + 2, 8);
    else x1 = s[2];
    uint64_t a = (x0 ^ S0) * K0;
    uint64_t b = (x1 ^ S1) * K1;
    a ^= (b >> 27) | (b << 37);
    a *= K2;
    b ^= (a >> 31) | (a << 33);
    b *= K3;
    a = mix64(a ^ b);
    b = mix64(b ^ (a * K4));
    *h0_out = a | 1ull;
    *h1_out = b;
    return;
  }
  int i = 0;
  uint64_t a = S0, b = S1;
  if (nw >= 8) {
#if defined(__AVX512DQ__) && defined(__AVX512VL__) && !defined(TLAC_NO_SIMD)
    __m256i vh = _mm256_set_epi64x((long long)K2, (long long)K1, (long long)K0, (long long)S0);
    const __m256i vm = _mm256_set_epi64x((long long)K3, (long long)K2, (long long)K1, (long long)K0);
    for (; i + 7 < nw; i += 8) {
      __m256i vw = _mm256_loadu_si256((const __m256i *)(s + i));
      vh = _mm256_mullo_epi64(_mm256_xor_si256(vh, vw), vm);
      vh = _mm256_xor_si256(vh, _mm256_srli_epi64(vh, 31));
      vh = _mm256_add_epi64(vh, _mm256_slli_epi64(_mm256_permute4x64_epi64(vh, 0x93), 17));
    }
    uint64_t t[4];
    _mm256_storeu_si256((__m256i *)t, vh);
#else
    uint64_t t[4] = {S0, K0, K1, K2};
    for (; i + 7 < nw; i += 8) {
      uint64_t w0, w1, w2, w3;
      memcpy(&w0, s + i, 8);
      memcpy(&w1, s + i + 2, 8);
      memcpy(&w2, s + i + 4, 8);
      memcpy(&w3, s + i + 6, 8);
      t[0] = (t[0] ^ w0) * K0; t[0] ^= t[0] >> 31;
      t[1] = (t[1] ^ w1) * K1; t[1] ^= t[1] >> 31;
      t[2] = (t[2] ^ w2) * K2; t[2] ^= t[2] >> 31;
      t[3] = (t[3] ^ w3) * K3; t[3] ^= t[3] >> 31;
      uint64_t r0 = t[0], r1 = t[1], r2 = t[2], r3 = t[3];
      t[0] += r3 << 17; t[1] += r0 << 17; t[2] += r1 << 17; t[3] += r2 << 17;
    }
#endif
    a = (t[0] * K0) ^ (t[2] * K2) ^ ((t[1] >> 27) | (t[1] << 37));
    b = (t[1] * K1) ^ (t[3] * K3) ^ ((t[2] >> 31) | (t[2] << 33));
  }
  for (; i + 1 < nw; i += 2) {
    uint64_t w;
    memcpy(&w, s + i, 8);
    a = (a ^ w) * K0;
    b = (b ^ w) * K1;
    a ^= (b >> 29) | (b << 35);
    b ^= (a >> 31) | (a << 33);
  }
  if (i < nw) {
    uint64_t w = s[i];
    a = (a ^ w) * K0;
    b = (b ^ w) * K1;
  }
  a ^= (uint64_t)nw * K4;
  b ^= (uint64_t)nw * K2;
  a ^= (b >> 27) | (b << 37);
  a *= K2;
  b ^= (a >> 31) | (a << 33);
  b *= K3;
  a = mix64(a ^ b);
  b = mix64(b ^ (a * K4));
  *h0_out = a | 1ull;
  *h1_out = b;
}

static inline uint64_t fptab_bytes(uint64_t nb) { return sizeof(fptab_t) + 64u + nb * sizeof(fpbucket_t); }

#define FP_KEEP_BYTES (4ull << 20)
static inline void fp_reclaim(void *p, uint64_t bytes) {
  if (bytes <= FP_KEEP_BYTES) return;
  uint64_t tail = bytes - FP_KEEP_BYTES;
  uint64_t align = tail >= (2ull << 20) ? (2ull << 20) : 4096ull;
  size_t len = (size_t)((tail + align - 1ull) & ~(align - 1ull));
  madvise((char *)p + FP_KEEP_BYTES, len, MADV_DONTNEED);
}

static void fp_tr_open(void) {
  const char *dir = getenv("TLAC_FP_TMP");
  if (!dir || !*dir) dir = getenv("TMPDIR");
  if (!dir || !*dir) dir = "/tmp";
  size_t n = strlen(dir) + 20;
  char *p = malloc(n);
  if (!p) { perror("malloc"); exit(75); }
  snprintf(p, n, "%s/tlac-fp-XXXXXX", dir);
  fp_tr_fd = mkstemp(p);
  if (fp_tr_fd < 0) { perror("TLAC_FP temp file"); free(p); exit(75); }
  fcntl(fp_tr_fd, F_SETFD, FD_CLOEXEC);
  unlink(p);
  free(p);
  fp_lvl_cap = 256;
  fp_lvl_off = calloc(fp_lvl_cap, sizeof(uint64_t));
  if (!fp_lvl_off) { perror("calloc"); exit(75); }
}

static void fp_tr_pwrite(const void *b, size_t n, uint64_t off) {
  const char *c = b;
  while (n) {
    ssize_t w = pwrite(fp_tr_fd, c, n, (off_t)off);
    if (w < 0) { if (errno == EINTR) continue; perror("TLAC_FP trace write"); _exit(75); }
    if (w == 0) { errno = EIO; perror("TLAC_FP trace write"); _exit(75); }
    c += w; n -= (size_t)w; off += (uint64_t)w;
  }
}

static void fp_tr_pread(void *b, size_t n, uint64_t off) {
  char *c = b;
  while (n) {
    ssize_t r = pread(fp_tr_fd, c, n, (off_t)off);
    if (r < 0) { if (errno == EINTR) continue; perror("TLAC_FP trace read"); _exit(75); }
    if (r == 0) { fprintf(stderr, "TLAC_FP: short read on trace file\n"); _exit(75); }
    c += r; n -= (size_t)r; off += (uint64_t)r;
  }
}

static void fp_tr_flush_level(uint64_t lvl, uint64_t nrecs) {
  if (lvl + 1 >= fp_lvl_cap) {
    size_t nc = fp_lvl_cap ? fp_lvl_cap * 2 : 256;
    while (nc <= lvl + 1) nc *= 2;
    uint64_t *np = realloc(fp_lvl_off, nc * sizeof(uint64_t));
    if (!np) { perror("realloc"); exit(75); }
    memset(np + fp_lvl_cap, 0, (nc - fp_lvl_cap) * sizeof(uint64_t));
    fp_lvl_off = np;
    fp_lvl_cap = nc;
  }
  uint64_t byte_off = fp_tr_recs * sizeof(uint64_t);
  size_t bytes = (size_t)nrecs * sizeof(uint64_t);
  fp_tr_pwrite(fp_tr_buf, bytes, byte_off);
#ifdef POSIX_FADV_DONTNEED
  if (bytes >= (1u << 20)) posix_fadvise(fp_tr_fd, (off_t)byte_off, (off_t)bytes, POSIX_FADV_DONTNEED);
#endif
  fp_lvl_off[lvl] = fp_tr_recs;
  fp_tr_recs += nrecs;
  fp_flushed_lvl = (int)lvl;
  fp_reclaim(fp_tr_buf, (uint64_t)bytes);
}

static fptab_t *fp_shard_grow(uint32_t si, uint64_t *old_bytes_out) {
  fptab_t *o = atomic_load_explicit(&fp_vtabs[si], memory_order_relaxed);
  uint64_t onb = o ? o->nb : 0;
  uint64_t nnb = !onb ? 16 : onb < 64 ? onb * 2 : ((onb * 13u) >> 3) & ~7ull;
  fptab_t *n = calloc(1, (size_t)fptab_bytes(nnb));
  if (!n) { perror("calloc"); exit(75); }
  n->nb = nnb;
  n->cap = nnb * FPB_SLOTS;
  n->b = (fpbucket_t *)(((uintptr_t)(n + 1) + 63u) & ~(uintptr_t)63u);
  for (uint64_t bi = 0; bi < onb; bi++) {
    fpbucket_t *ob = &o->b[bi];
    for (uint32_t ok = 0; ok < FPB_SLOTS; ok++) {
      uint64_t h0 = atomic_load_explicit(&ob->h0[ok], memory_order_relaxed);
      if (!h0) break;
      uint64_t h1 = atomic_load_explicit(&ob->h1[ok], memory_order_relaxed);
      uint64_t nbi = ((uint64_t)(uint32_t)h0 * nnb) >> 32;
      for (;;) {
        fpbucket_t *nbk = &n->b[nbi];
        uint32_t nk = 0;
        for (; nk < FPB_SLOTS; nk++) {
          if (atomic_load_explicit(&nbk->h0[nk], memory_order_relaxed) == 0) {
            atomic_store_explicit(&nbk->h1[nk], h1, memory_order_relaxed);
            atomic_store_explicit(&nbk->h0[nk], h0, memory_order_relaxed);
            break;
          }
        }
        if (nk < FPB_SLOTS) break;
        if (++nbi == nnb) nbi = 0;
      }
    }
  }
  atomic_store_explicit(&fp_vtabs[si], n, memory_order_release);
  *old_bytes_out = o ? fptab_bytes(onb) : 0;
  return o;
}

static inline __attribute__((always_inline)) int fp_probe(fptab_t *tb, uint64_t h0, uint64_t h1, uint64_t *slot) {
  uint64_t nb = tb->nb;
  uint64_t bi = ((uint64_t)(uint32_t)h0 * nb) >> 32;
  for (;;) {
    fpbucket_t *bk = &tb->b[bi];
    for (uint32_t k = 0; k < FPB_SLOTS; k++) {
      uint64_t a0 = atomic_load_explicit(&bk->h0[k], memory_order_acquire);
      if (a0 == 0) {
        *slot = (bi << 2) | (uint64_t)k;
        return 0;
      }
      if (a0 == h0 && atomic_load_explicit(&bk->h1[k], memory_order_relaxed) == h1) return 1;
    }
    if (++bi == nb) bi = 0;
  }
}

static inline __attribute__((always_inline)) int fp_insert_locked(uint64_t h0, uint64_t h1, fptab_t *old_tb, uint64_t old_slot, fptab_t **ret_out, uint64_t *ret_b_out) {
  uint32_t si = (uint32_t)((h0 >> 40) & (NSHARD - 1));
  shard_t *sh = &shards[si];
  fptab_t *tb = atomic_load_explicit(&fp_vtabs[si], memory_order_relaxed);
  *ret_out = NULL;
  *ret_b_out = 0;
  if (!tb || (sh->cnt + 1) * 8 > tb->cap * 7) {
    *ret_out = fp_shard_grow(si, ret_b_out);
    tb = atomic_load_explicit(&fp_vtabs[si], memory_order_relaxed);
  }
  uint64_t slot;
  if (tb == old_tb && atomic_load_explicit(&tb->b[old_slot >> 2].h0[old_slot & 3u], memory_order_relaxed) == 0) {
    slot = old_slot;
  } else {
    if (fp_probe(tb, h0, h1, &slot)) return 0;
  }
  fpbucket_t *bk = &tb->b[slot >> 2];
  uint32_t k = (uint32_t)(slot & 3u);
  atomic_store_explicit(&bk->h1[k], h1, memory_order_relaxed);
  atomic_store_explicit(&bk->h0[k], h0, memory_order_release);
  sh->cnt++;
  return 1;
}

static int fp_insert_only(uint64_t h0, uint64_t h1) {
  uint32_t si = (uint32_t)((h0 >> 40) & (NSHARD - 1));
  fptab_t *tb = atomic_load_explicit(&fp_vtabs[si], memory_order_acquire);
  uint64_t slot = 0;
  if (tb && fp_probe(tb, h0, h1, &slot)) return 0;
  fptab_t *ro = NULL;
  uint64_t rb = 0;
  lock(&shards[si].lk);
  int isnew = fp_insert_locked(h0, h1, tb, slot, &ro, &rb);
  unlock(&shards[si].lk);
  if (ro) tl_retire(ro, rb);
  return isnew;
}

static void fp_alloc_chunk(void) {
  int nxt = fp_cur ^ 1;
  if (ch_end > 0) fp_valid_buf[nxt][(ch_end - 1u) >> 6] = UINT64_MAX;
  ch_cur = atomic_fetch_add_explicit(&nalloc, 64u, memory_order_relaxed);
  ch_end = ch_cur + 64u;
  if (ch_end >= HOLE || (NW && ch_end > ((1ull << 38) / ((uint64_t)NW * 4u))))
    tl_fail(75 | TL_LOCAL, "TLAC_FP: level state buffer full");
}

static void fp_close_chunk(void) {
  if (ch_end > 0) {
    int nxt = fp_cur ^ 1;
    uint64_t base = ch_end - 64u;
    uint64_t used = ch_cur - base;
    uint64_t mask = used == 64u ? UINT64_MAX : used == 0 ? 0ull : ((1ull << used) - 1ull);
    fp_valid_buf[nxt][base >> 6] = mask;
    if (in_search && !fp_notrace) {
      for (uint64_t i = ch_cur; i < ch_end; i++) fp_tr_buf[i] = UINT64_MAX;
    }
  }
  ch_cur = ch_end = 0;
}

static int64_t fp_insert_init(const uint32_t *s, int *isnew) {
  uint64_t h0, h1;
  shash128_fp(s, NW, &h0, &h1);
  if (!fp_insert_only(h0, h1)) { *isnew = 0; return 0; }
  if (__builtin_expect(ch_cur == ch_end, 0)) fp_alloc_chunk();
  uint64_t idx = ch_cur++;
  tstat_add(&tstat[tid].nnew, 1);
  uint32_t *nxt = fp_buf[fp_cur ^ 1];
  if (NW) memcpy(nxt + idx * (uint64_t)NW, s, (size_t)NW * 4u);
  *isnew = 1;
  return (int64_t)idx;
}


static inline uint64_t vtab_bytes(uint64_t nb) { return sizeof(vtab_t) + 64u + nb * sizeof(vbucket_t); }

static inline __attribute__((always_inline)) uint64_t vb_index(uint64_t h, uint64_t nb) {
  return ((uint64_t)(uint32_t)h * nb) >> 32;
}

static inline __attribute__((always_inline)) uint32_t vb_match_mask(uint64_t w0, uint64_t w1, uint8_t f) {
#if defined(__SSE2__) && !defined(TLAC_NO_SIMD)
  __m128i v = _mm_set_epi64x((long long)w1, (long long)w0);
  __m128i t = _mm_set1_epi8((char)f);
  return (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(v, t)) & 0x0FFFu;
#else
  uint64_t rep = (uint64_t)f * 0x0101010101010101ull;
  uint64_t x0 = w0 ^ rep, x1 = w1 ^ rep;
  uint64_t z0 = ~((((x0 & 0x7F7F7F7F7F7F7F7Full) + 0x7F7F7F7F7F7F7F7Full) | x0) | 0x7F7F7F7F7F7F7F7Full);
  uint64_t z1 = ~((((x1 & 0x7F7F7F7F7F7F7F7Full) + 0x7F7F7F7F7F7F7F7Full) | x1) | 0x7F7F7F7F7F7F7F7Full);
  uint32_t m0 = (uint32_t)(((z0 >> 7) * 0x0102040810204080ull) >> 56);
  uint32_t m1 = (uint32_t)(((z1 >> 7) * 0x0102040810204080ull) >> 56) & 0x0Fu;
  return m0 | (m1 << 8);
#endif
}

static inline __attribute__((always_inline)) uint32_t vb_empty_mask(uint64_t w0, uint64_t w1) {
#if defined(__SSE2__) && !defined(TLAC_NO_SIMD)
  __m128i v = _mm_set_epi64x((long long)w1, (long long)w0);
  return (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi8(v, _mm_setzero_si128())) & 0x0FFFu;
#else
  uint64_t z0 = ~((((w0 & 0x7F7F7F7F7F7F7F7Full) + 0x7F7F7F7F7F7F7F7Full) | w0) | 0x7F7F7F7F7F7F7F7Full);
  uint64_t z1 = ~((((w1 & 0x7F7F7F7F7F7F7F7Full) + 0x7F7F7F7F7F7F7F7Full) | w1) | 0x7F7F7F7F7F7F7F7Full);
  uint32_t m0 = (uint32_t)(((z0 >> 7) * 0x0102040810204080ull) >> 56);
  uint32_t m1 = (uint32_t)(((z1 >> 7) * 0x0102040810204080ull) >> 56) & 0x0Fu;
  return m0 | (m1 << 8);
#endif
}

static inline uint8_t vb_slot_fp(const vbucket_t *bk, uint32_t k) {
  uint64_t w = k < 8 ? atomic_load_explicit(&bk->c0, memory_order_relaxed)
                     : atomic_load_explicit(&bk->c1, memory_order_relaxed);
  return (uint8_t)(w >> ((k & 7u) * 8u));
}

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
  int i = 0;
#if defined(__AVX512F__) && !defined(TLAC_NO_SIMD)
  for (; i + 16 <= nw; i += 16) {
    __m512i va = _mm512_loadu_si512((const void *)(a + i));
    __m512i vb = _mm512_loadu_si512((const void *)(b + i));
    if (_mm512_cmpeq_epi32_mask(va, vb) != 0xFFFFu) return 0;
  }
#endif
#if defined(__AVX512VL__) && defined(__AVX512F__) && !defined(TLAC_NO_SIMD)
  for (; i + 8 <= nw; i += 8) {
    __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
    __m256i vb = _mm256_loadu_si256((const __m256i *)(b + i));
    if (_mm256_cmpeq_epi32_mask(va, vb) != 0xFFu) return 0;
  }
#elif defined(__AVX2__) && !defined(TLAC_NO_SIMD)
  for (; i + 8 <= nw; i += 8) {
    __m256i va = _mm256_loadu_si256((const __m256i *)(a + i));
    __m256i vb = _mm256_loadu_si256((const __m256i *)(b + i));
    if ((uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi32(va, vb)) != 0xFFFFFFFFu) return 0;
  }
#endif
#if defined(__AVX512VL__) && defined(__AVX512F__) && !defined(TLAC_NO_SIMD)
  for (; i + 4 <= nw; i += 4) {
    __m128i va = _mm_loadu_si128((const __m128i *)(a + i));
    __m128i vb = _mm_loadu_si128((const __m128i *)(b + i));
    if (_mm_cmpeq_epi32_mask(va, vb) != 0xFu) return 0;
  }
#elif defined(__SSE2__) && !defined(TLAC_NO_SIMD)
  for (; i + 4 <= nw; i += 4) {
    __m128i va = _mm_loadu_si128((const __m128i *)(a + i));
    __m128i vb = _mm_loadu_si128((const __m128i *)(b + i));
    if ((uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi32(va, vb)) != 0xFFFFu) return 0;
  }
#endif
  for (; i + 2 <= nw; i += 2) {
    uint64_t x, y;
    memcpy(&x, a + i, 8);
    memcpy(&y, b + i, 8);
    if (x != y) return 0;
  }
  if (i < nw) return a[i] == b[i];
  return 1;
}

static void shard_grow(uint32_t si) {
  vtab_t *o = atomic_load_explicit(&vtabs[si], memory_order_relaxed);
  uint64_t onb = o ? o->nb : 0;
  uint64_t nnb = !onb ? 16 : onb < 64 ? onb * 2 : ((onb * 13u) >> 3) & ~7ull;
  vtab_t *n = calloc(1, (size_t)vtab_bytes(nnb));
  if (!n) { perror("calloc"); exit(75); }
  n->nb = nnb;
  n->cap = nnb * VB_SLOTS;
  n->b = (vbucket_t *)(((uintptr_t)(n + 1) + 63u) & ~(uintptr_t)63u);
  for (uint64_t bi = 0; bi < onb; bi++) {
    if (bi + 1 < onb) {
      vbucket_t *pb = &o->b[bi + 1];
      uint64_t pw0 = atomic_load_explicit(&pb->c0, memory_order_relaxed);
      uint64_t pw1 = atomic_load_explicit(&pb->c1, memory_order_relaxed);
      uint32_t pm = (~vb_empty_mask(pw0, pw1)) & 0x0FFFu;
      while (pm) {
        uint32_t pk = (uint32_t)__builtin_ctz(pm);
        pm &= pm - 1u;
        uint32_t pe = atomic_load_explicit(&pb->tab[pk], memory_order_relaxed);
        if (__builtin_expect(views != NULL, 0)) __builtin_prefetch(&views[pe - 1]);
        else {
          const uint32_t *sp = states + (uint64_t)(pe - 1) * NW;
          __builtin_prefetch(sp);
          if (NW > 16) __builtin_prefetch(sp + 16);
        }
      }
    }
    vbucket_t *ob = &o->b[bi];
    uint64_t ow0 = atomic_load_explicit(&ob->c0, memory_order_relaxed);
    uint64_t ow1 = atomic_load_explicit(&ob->c1, memory_order_relaxed);
    uint32_t om = (~vb_empty_mask(ow0, ow1)) & 0x0FFFu;
    while (om) {
      uint32_t ok = (uint32_t)__builtin_ctz(om);
      om &= om - 1u;
      uint8_t f = ok < 8 ? (uint8_t)(ow0 >> (ok * 8u)) : (uint8_t)(ow1 >> ((ok - 8u) * 8u));
      uint32_t e = atomic_load_explicit(&ob->tab[ok], memory_order_relaxed);
      uint64_t h = __builtin_expect(views != NULL, 0) ? mix64((uint64_t)views[e - 1]) : shash(states + (uint64_t)(e - 1) * NW);
      uint64_t nbi = vb_index(h, nnb);
      for (;;) {
        vbucket_t *nbk = &n->b[nbi];
        uint64_t nw0 = atomic_load_explicit(&nbk->c0, memory_order_relaxed);
        uint64_t nw1 = atomic_load_explicit(&nbk->c1, memory_order_relaxed);
        uint32_t em = vb_empty_mask(nw0, nw1);
        if (em) {
          uint32_t nk = (uint32_t)__builtin_ctz(em);
          atomic_store_explicit(&nbk->tab[nk], e, memory_order_relaxed);
          if (nk < 8) atomic_store_explicit(&nbk->c0, nw0 | ((uint64_t)f << (nk * 8u)), memory_order_relaxed);
          else atomic_store_explicit(&nbk->c1, nw1 | ((uint64_t)f << ((nk - 8u) * 8u)), memory_order_relaxed);
          break;
        }
        if (++nbi == nnb) nbi = 0;
      }
    }
  }
  atomic_store_explicit(&vtabs[si], n, memory_order_release);
  if (o) tl_retire(o, vtab_bytes(onb));
}

static inline __attribute__((always_inline)) int64_t vprobe_nw(vtab_t *tb, const uint32_t *s, uint64_t h, uint64_t *slot, int nw) {
  uint64_t nb = tb->nb, bi = vb_index(h, nb);
  uint8_t f = (uint8_t)(0x80u | (h >> 57));
  for (;;) {
    vbucket_t *bk = &tb->b[bi];
    uint64_t w0 = atomic_load_explicit(&bk->c0, memory_order_acquire);
    uint64_t w1 = atomic_load_explicit(&bk->c1, memory_order_acquire);
    uint32_t m = vb_match_mask(w0, w1, f);
    while (m) {
      uint32_t k = (uint32_t)__builtin_ctz(m);
      m &= m - 1u;
      uint32_t e = atomic_load_explicit(&bk->tab[k], memory_order_relaxed);
      if (st_eq_nw(states + (uint64_t)(e - 1) * (uint64_t)nw, s, nw)) return (int64_t)e - 1;
    }
    uint32_t em = vb_empty_mask(w0, w1);
    if (em) {
      *slot = (bi << 4) | (uint64_t)__builtin_ctz(em);
      return -1;
    }
    if (++bi == nb) bi = 0;
  }
}

static inline int64_t vprobe(vtab_t *tb, const uint32_t *s, uint64_t h, uint64_t *slot) {
  return vprobe_nw(tb, s, h, slot, NW);
}

static void alloc_chunk(void) {
  ch_cur = atomic_fetch_add_explicit(&nalloc, CHUNK_IX, memory_order_relaxed);
  ch_end = ch_cur + CHUNK_IX;
  if (ch_end >= HOLE) tl_fail(75 | TL_LOCAL, "state table full");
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
  if (!tb || (sh->cnt + 1) * 8 > tb->cap * 7) { shard_grow(si); tb = atomic_load_explicit(&vtabs[si], memory_order_relaxed); }
  uint64_t slot;
  if (tb == old_tb && vb_slot_fp(&tb->b[old_slot >> 4], (uint32_t)(old_slot & 15u)) == 0) {
    slot = old_slot;
  } else {
    int64_t r = vprobe_nw(tb, s, h, &slot, nw);
    if (r >= 0) { *isnew = 0; return r; }
  }
  if (__builtin_expect(ch_cur == ch_end, 0)) alloc_chunk();
  uint64_t idx = ch_cur++;
  tstat_add(&tstat[tid].nnew, 1);
  if (nw == 2) { memcpy(states + idx * 2, s, 8); }
  else if (nw == 4) memcpy(states + idx * 4, s, 16);
  else if (nw == 3) { memcpy(states + idx * 3, s, 8); states[idx * 3 + 2] = s[2]; }
  else if (nw == 1) states[idx] = s[0];
  else if (nw) memcpy(states + idx * (uint64_t)nw, s, (size_t)nw * 4);
  parent[idx] = par;
  vbucket_t *bk = &tb->b[slot >> 4];
  uint32_t k = (uint32_t)(slot & 15u);
  atomic_store_explicit(&bk->tab[k], (uint32_t)(idx + 1), memory_order_relaxed);
  if (k < 8) {
    uint64_t w0 = atomic_load_explicit(&bk->c0, memory_order_relaxed);
    atomic_store_explicit(&bk->c0, w0 | ((uint64_t)f << (k * 8u)), memory_order_release);
  } else {
    uint64_t w1 = atomic_load_explicit(&bk->c1, memory_order_relaxed);
    atomic_store_explicit(&bk->c1, w1 | ((uint64_t)f << ((k - 8u) * 8u)), memory_order_release);
  }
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
  uint64_t nb = tb->nb, bi = vb_index(h, nb);
  uint8_t f = (uint8_t)(0x80u | (h >> 57));
  for (;;) {
    vbucket_t *bk = &tb->b[bi];
    uint64_t w0 = atomic_load_explicit(&bk->c0, memory_order_acquire);
    uint64_t w1 = atomic_load_explicit(&bk->c1, memory_order_acquire);
    uint32_t m = vb_match_mask(w0, w1, f);
    while (m) {
      uint32_t k = (uint32_t)__builtin_ctz(m);
      m &= m - 1u;
      uint32_t e = atomic_load_explicit(&bk->tab[k], memory_order_relaxed);
      if (views[e - 1] == vw) return (int64_t)e - 1;
    }
    uint32_t em = vb_empty_mask(w0, w1);
    if (em) {
      *slot = (bi << 4) | (uint64_t)__builtin_ctz(em);
      return -1;
    }
    if (++bi == nb) bi = 0;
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
  if (!tb || (sh->cnt + 1) * 8 > tb->cap * 7) { shard_grow(si); tb = atomic_load_explicit(&vtabs[si], memory_order_relaxed); }
  uint64_t slot;
  if (tb == old_tb && vb_slot_fp(&tb->b[old_slot >> 4], (uint32_t)(old_slot & 15u)) == 0) {
    slot = old_slot;
  } else {
    int64_t r = vprobe_view(tb, vw, h, &slot);
    if (r >= 0) { unlock(&sh->lk); *isnew = 0; return r; }
  }
  if (__builtin_expect(ch_cur == ch_end, 0)) alloc_chunk();
  uint64_t idx = ch_cur++;
  tstat_add(&tstat[tid].nnew, 1);
  if (NW) memcpy(states + idx * (uint64_t)NW, s, (size_t)NW * 4);
  parent[idx] = par;
  views[idx] = vw;
  vbucket_t *bk = &tb->b[slot >> 4];
  uint32_t k = (uint32_t)(slot & 15u);
  atomic_store_explicit(&bk->tab[k], (uint32_t)(idx + 1), memory_order_relaxed);
  if (k < 8) {
    uint64_t w0 = atomic_load_explicit(&bk->c0, memory_order_relaxed);
    atomic_store_explicit(&bk->c0, w0 | ((uint64_t)f << (k * 8u)), memory_order_release);
  } else {
    uint64_t w1 = atomic_load_explicit(&bk->c1, memory_order_relaxed);
    atomic_store_explicit(&bk->c1, w1 | ((uint64_t)f << ((k - 8u) * 8u)), memory_order_release);
  }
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
  for (int i = 0; i < NT; i++) n += tstat_get(&tstat[i].nnew);
  return n;
}

static uint64_t total_gen(void) {
  uint64_t g = 0;
  for (int i = 0; i < NT; i++) g += tstat_get(&tstat[i].gen);
  return g;
}

static uint64_t queued(void) {
  if (DISK) return dqueue;
  if (FP_MODE) {
    uint64_t n = atomic_load_explicit(&nalloc, memory_order_relaxed);
    uint64_t x = atomic_load_explicit(&next_ix, memory_order_relaxed);
    uint64_t rem = x < lvl_hi ? lvl_hi - x : 0;
    return rem + n;
  }
  uint64_t n = atomic_load(&nalloc), x = atomic_load(&next_ix);
  uint64_t lo = x < lvl_hi ? x : lvl_hi;
  return n > lo ? n - lo : 0;
}

#define PHC(p, st, e) ({ int _sp = tl_phase; const V *_ss = tl_phstate; tl_phase = (p); tl_phstate = (st); int _r = (e); tl_phase = _sp; tl_phstate = _ss; _r; })

static void fprint_vars(FILE *f, int k, const V *b, int init) {
  if (k) fprintf(f, "State %d:%s\n", k, init ? " <Initial predicate>" : "");
  for (int i = 0; i < NV; i++) {
    fprintf(f, NV == 1 ? "%s = " : "/\\ %s = ", tl_spec.varnames[i]);
    tl_print(f, b[i]);
    fputc('\n', f);
  }
  fputc('\n', f);
}

static void fprint_state(FILE *f, int k, const V *s, int init) {
  if (!tl_spec.boxall) { fprint_vars(f, k, s, init); return; }
  V b[NV];
  tl_spec.boxall(s, b);
  fprint_vars(f, k, b, init);
}

static void print_vars(int k, const V *b, int init) {
  fprint_vars(stdout, k, b, init);
}

static void print_state(int k, const V *s, int init) {
  fprint_state(stdout, k, s, init);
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
      if ((s[i] & VT) || VHASLAZY(s[i]) || tl_v_has_lazy_walk(s[i])) { fprintf(stderr, "TLAC_ASSERT_LAZY: pack lazy slot %d\n", i); abort(); }
    }
  }
#endif
  if (tl_spec.pack) {
    int ok = tl_spec.pack(s, w);
#ifdef TLAC_ORACLE
    if (ok && __builtin_expect(ofp != NULL, 0)) oracle_check_pack(s, w);
#endif
    return ok;
  }
  memcpy(w, s, (size_t)NW * 4);
#ifdef TLAC_ORACLE
  if (__builtin_expect(ofp != NULL, 0)) oracle_check_pack(s, w);
#endif
  return 1;
}

#ifdef TLAC_ORACLE
static __attribute__((noinline)) void oracle_check_pack(const V *s, const uint32_t *w) {
  if (!NV) return;
  int svt = tl_transient;
  tl_transient = 1;
  uint64_t m = TL_MARK();
  V u[NS ? NS : 1];
  unpack(w, u);
  if (tl_spec.boxall) {
    V b0[NV], b1[NV];
    tl_spec.boxall(s, b0);
    tl_spec.boxall(u, b1);
    for (int i = 0; i < NV; i++) {
      if (!veq(b0[i], b1[i])) {
        tl_err_lock();
        printf("Error: oracle mismatch: pack/unpack round trip failed on variable %s\n", tl_spec.varnames[i]);
        fflush(stdout);
        oracle_abort();
        _exit(7);
      }
    }
  } else {
    for (int i = 0; i < NS; i++) {
      if (!veq(s[i], u[i])) {
        tl_err_lock();
        printf("Error: oracle mismatch: pack/unpack round trip failed on slot %d\n", i);
        fflush(stdout);
        oracle_abort();
        _exit(7);
      }
    }
  }
  TL_REL0(m);
  tl_transient = svt;
}

static __attribute__((noinline)) void oracle_check_canon_pack(const V *ps, const uint32_t *w) {
  if (!NV) return;
  uint32_t w0[NW ? NW : 1], w2[NW ? NW : 1];
  w0[0] = 0; w2[0] = 0;
  if (tl_spec.pack) {
    if (tl_spec.pack(ps, w0)) oracle_check_pack(ps, w0);
  }
  int svt = tl_transient;
  tl_transient = 1;
  uint64_t m = TL_MARK();
  V u[NS ? NS : 1];
  unpack(w, u);
  int ok2 = tl_spec.pack ? tl_spec.pack(u, w2) : (memcpy(w2, u, (size_t)NW * 4), 1);
  if (!ok2 || (NW && memcmp(w, w2, (size_t)NW * 4) != 0)) {
    tl_err_lock();
    printf("Error: oracle mismatch: canon_pack/unpack round trip failed\n");
    fflush(stdout);
    oracle_abort();
    _exit(7);
  }
  TL_REL0(m);
  tl_transient = svt;
}
#endif

static void print_packed(int k, const uint32_t *w, int init) {
  V s[NS];
  unpack(w, s);
  print_state(k, s, init);
}


static void fvals(FILE *f, const V *b) {
  for (int i = 0; i < NV; i++) { fputc('\t', f); tl_oprint(f, b[i]); }
}

static void fslots(FILE *f, const V *s) {
  if (!tl_spec.boxall) { fvals(f, s); return; }
  V b[NV];
  tl_spec.boxall(s, b);
  fvals(f, b);
}

static void ovals(const V *b) { fvals(ofp, b); }

static void oslots(const V *s) { fslots(ofp, s); }

static void opacked(const uint32_t *w) {
  V s[NS];
  unpack(w, s);
  oslots(s);
}

static inline int rflt_hit(const uint32_t *w, uint64_t h);

static inline V *persist_slots(V *s1, V *psb, int sites) {
  if (ALL_TYPED) return s1;
  if (tl_spec.typed) {
    memcpy(psb, s1, (size_t)NS * sizeof(V));
    for (int k = 0; k < n_untyped; k++) {
      int i = untyped_ix[k];
      if (sites) TL_SITE(tl_spec.nsites + i);
      if (psb[i] != VOOT) psb[i] = tl_persist(tl_norm_state(psb[i]));
    }
  } else {
    for (int i = 0; i < NS; i++) {
      if (sites) TL_SITE(tl_spec.nsites + i);
      psb[i] = tl_persist(tl_norm_state(s1[i]));
    }
  }
  if (sites) TL_SITE(0);
  return psb;
}

static inline int pack_canon(const V *ps, uint32_t *w, int use_rflt) {
  if (tl_spec.canon_pack) {
    if (use_rflt) {
      if (!pack(ps, w)) return 0;
      if (rflt_hit(w, shash(w))) return -1;
    }
    int ok = tl_spec.canon_pack(ps, w) ? 1 : 0;
#ifdef TLAC_ORACLE
    if (ok && __builtin_expect(ofp != NULL, 0)) oracle_check_canon_pack(ps, w);
#endif
    return ok;
  }
  if (!tl_spec.nsym || tl_spec.pack) {
    if (!pack(ps, w)) return 0;
  }
  if (tl_spec.nsym) {
    if (use_rflt) {
      const uint32_t *rw = tl_spec.pack ? w : ps;
      if (rflt_hit(rw, shash(rw))) return -1;
    }
    V tmp[NS];
    int sv = tl_transient;
    tl_transient = 0;
    memcpy(tmp, ps, (size_t)NS * sizeof(V));
    tl_spec.canon(tmp);
    tl_transient = sv;
    pack(tmp, w);
  }
  return 1;
}

static inline int persist_and_pack(V *s1, V *psb, V **ps_out, uint32_t *w, int sites, int use_rflt) {
  V *ps = persist_slots(s1, psb, sites);
  if (ps_out) *ps_out = ps;
  int ok = pack_canon(ps, w, use_rflt);
  if (__builtin_expect(ok == 0 && tl_spec.reunbox != NULL, 0)) {
    V rs[2 * NS];
    memcpy(rs, s1, 2 * (size_t)NS * sizeof(V));
    if (tl_spec.reunbox(rs)) {
      if (ALL_TYPED) {
        memcpy(psb, rs, (size_t)NS * sizeof(V));
        ps = psb;
      } else {
        ps = persist_slots(rs, psb, sites);
      }
      if (ps_out) *ps_out = ps;
      ok = pack_canon(ps, w, use_rflt);
    }
  }
  return ok;
}

static void oemit(V *s1) {
  V psb[NS], u[NS];
  uint32_t w[NW ? NW : 1];
  int ok = persist_and_pack(s1, psb, NULL, w, 0, 0);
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
  fcntl(fd[1], F_SETFD, FD_CLOEXEC);
  signal(SIGPIPE, SIG_IGN);
  ofp = fdopen(fd[1], "w");
  setvbuf(ofp, NULL, _IOFBF, 1 << 16);
  fputc('H', ofp);
  for (int i = 0; i < NV; i++) fprintf(ofp, "\t%s", tl_spec.varnames[i]);
  fputc('\n', ofp);
  if (tl_spec.nmax > 0) {
    fputs("MH", ofp);
    for (int i = 0; i < tl_spec.nmax; i++) fprintf(ofp, "\t%s", tl_spec.maxnames[i]);
    fputc('\n', ofp);
  }
}

static void oracle_disk_sample(void);

static void oracle_end(void) {
  if (!ofp || odone) return;
  odone = 1;
  if (ninit && ninit <= 100000) {
    for (uint64_t i = 0; i < ninit; i++) if (parent[i] != HOLE) { fputc('I', ofp); opacked(states + i * NW); fputc('\n', ofp); }
    fputs("IE\n", ofp);
  }
  if (DISK) {
    oracle_disk_sample();
  } else {
    if (NMAX && bfsdone) {
      for (uint64_t i = 0; i < lvl_lo; i++) {
        if (parent[i] == HOLE) continue;
        fputs("MS", ofp);
        opacked(states + i * NW);
        fputc('\n', ofp);
      }
      for (int k = 0; k < NMAX; k++) {
        uint64_t b = atomic_load(&mx[k].best);
        if (!b) fprintf(ofp, "MX\t%d\t0\t0\n", k);
        else {
          int32_t mv = (int32_t)((uint32_t)(b >> 32) ^ 0x80000000u);
          fprintf(ofp, "MX\t%d\t1\t%d", k, mv);
          opacked(states + (uint64_t)mx[k].ref * NW);
          fputc('\n', ofp);
        }
      }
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
  if (FP_MODE) { fp_print_trace(last, (int)lvl_depth, extra, NULL); return; }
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

static void print_trace_vars(int64_t last, const V *extra_vars) {
  if (DISK) { dprint_trace_vars(last, extra_vars); return; }
  if (FP_MODE) { fp_print_trace(last, (int)lvl_depth, NULL, extra_vars); return; }
  uint64_t len = 0;
  for (int64_t i = last; i >= 0; i = parent[i] == 0xFFFFFFFFu ? -1 : (int64_t)parent[i]) len++;
  int64_t *chain = malloc(sizeof(int64_t) * (len + 1));
  uint64_t c = 0;
  for (int64_t i = last; i >= 0; i = parent[i] == 0xFFFFFFFFu ? -1 : (int64_t)parent[i]) chain[c++] = i;
  int k = 1;
  for (uint64_t i = c; i-- > 0;) { print_packed(k, states + (uint64_t)chain[i] * NW, k == 1); k++; }
  if (extra_vars) print_vars(k, extra_vars, 0);
  free(chain);
}

static void mem_stats(void) {
  tl_mem m;
  tl_mem_stats(&m);
  if (FP_MODE) {
    uint64_t ns = distinct(), vis = sizeof shards + sizeof fp_vtabs;
    for (uint32_t i = 0; i < NSHARD; i++) {
      fptab_t *t = atomic_load(&fp_vtabs[i]); if (t) vis += fptab_bytes(t->nb);
    }
    uint64_t nxt_alloc = atomic_load(&nalloc);
    uint64_t front_b = (fp_cur_alloc + nxt_alloc) * (uint64_t)NW * 4u;
    uint64_t tr_disk_b = fp_tr_recs * sizeof(uint64_t);
    unsigned long hwm = 0;
    char ln[256];
    FILE *f = fopen("/proc/self/status", "r");
    if (f) { while (fgets(ln, sizeof ln, f)) if (sscanf(ln, "VmHWM: %lu", &hwm) == 1) break; fclose(f); }
    uint64_t hwm_b = (uint64_t)hwm << 10;
    double d = ns ? (double)ns : 1.0;
    struct { const char *name; uint64_t b; } r[] = {
      {"value payload", m.payload}, {"value headers", m.headers}, {"heap chunk slack", m.heap - m.payload - m.headers - m.tails}, {"slab chunk tails", m.tails},
      {"value offsets", m.off}, {"intern index", m.index}, {"retired intern tables", m.retired}, {"visited index", vis},
      {"frontier states", front_b}, {"trace disk", tr_disk_b}, {"arenas last expansion", m.ta_cur},
      {"arena peaks summed", m.ta_sum}, {"RSS", m.rss}, {"VmHWM", hwm_b},
    };
    printf("Memory (MB, bytes per state):");
    for (size_t i = 0; i < sizeof r / sizeof r[0]; i++) printf("%s %s %llu %.1f", i ? "," : "", r[i].name, (unsigned long long)(r[i].b >> 20), (double)r[i].b / d);
    printf(", largest arena %llu MB\n", (unsigned long long)(m.ta_max >> 20));
    static const char *kn[] = {"bool", "int", "string", "set", "fcn", "lazy", "model value"};
    uint64_t tv = 0;
    printf("Interned values (count, per state):");
    for (int k = 0; k < 7; k++) { printf(" %s %llu %.3f,", kn[k], (unsigned long long)m.vals[k], (double)m.vals[k] / d); tv += m.vals[k]; }
    printf(" all %llu %.3f, records in slabs %llu, record shapes %llu\n", (unsigned long long)tv, (double)tv / d, (unsigned long long)m.slab, (unsigned long long)m.shapes);
    return;
  }
  uint64_t ns = distinct(), na = atomic_load(&nalloc), vis = sizeof shards + sizeof vtabs;
  for (uint32_t i = 0; i < NSHARD; i++) {
    vtab_t *t = atomic_load(&vtabs[i]); if (t) vis += vtab_bytes(t->nb);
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
  printf("%llu states generated, %llu distinct states found, %llu states left on queue.\n",
         (unsigned long long)total_gen(), (unsigned long long)distinct(), (unsigned long long)queued());
  if (getenv("TLAC_MEMSTATS")) mem_stats();
}

static void max_eval(const V *s, int64_t ix) {
  int64_t r[NMAX];
  PHC(PH_MAX, s, (tl_spec.maxv((V *)s, r), 0));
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
  if (FP_MODE) { fp_max_print(); return; }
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

static __thread jmp_buf ser_jb;
static void ser_abort(int code) { (void)code; longjmp(ser_jb, 1); }

static int read_replay_sidecar(char *buf, size_t cap, char *fld[10]) {
  char exe[4096];
  ssize_t n = readlink("/proc/self/exe", exe, sizeof exe - 8);
  if (n <= 0) return 0;
  memcpy(exe + n, ".replay", 8);
  FILE *f = fopen(exe, "r");
  if (!f) return 0;
  size_t r = fread(buf, 1, cap - 1, f);
  fclose(f);
  buf[r] = 0;
  char *p = buf;
  for (int i = 0; i < 10; i++) {
    if (!p) return 0;
    fld[i] = p;
    char *nl = strchr(p, '\n');
    p = nl ? (*nl = 0, nl + 1) : NULL;
  }
  return 1;
}

static int64_t mono_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}

static int invoke_replay(char *fld[10], const char *body, size_t blen, char **out_resp) {
  int pin[2], pout[2];
  if (pipe(pin) < 0) return 125;
  if (pipe(pout) < 0) { close(pin[0]); close(pin[1]); return 125; }
  pid_t pid = fork();
  if (pid < 0) { close(pin[0]); close(pin[1]); close(pout[0]); close(pout[1]); return 125; }
  if (pid == 0) {
    dup2(pin[0], 0); dup2(pout[1], 1);
    int dn = open("/dev/null", O_WRONLY);
    if (dn >= 0) { dup2(dn, 2); if (dn > 2) close(dn); }
    close(pin[0]); close(pin[1]); close(pout[0]); close(pout[1]);
    if (ofp) close(fileno(ofp));
    execl(fld[0], fld[0], "--replay", fld[1], fld[2], fld[3], fld[4], fld[5], fld[6], fld[7], fld[8], fld[9], (char *)NULL);
    execlp("java", "java", "-Xss16m", "-cp", fld[5], "TlacReplay", fld[6], fld[7], fld[8], fld[3], fld[9], (char *)NULL);
    _exit(127);
  }
  close(pin[0]); close(pout[1]);
  fcntl(pin[1], F_SETFL, O_NONBLOCK);
  fcntl(pout[0], F_SETFL, O_NONBLOCK);
  const char *tms_e = getenv("TLAC_REPLAY_TIMEOUT_MS");
  const char *te = getenv("TLAC_REPLAY_TIMEOUT");
  int64_t tms = (tms_e && atoi(tms_e) > 0) ? (int64_t)atoi(tms_e)
              : (te && atoi(te) > 0) ? (int64_t)atoi(te) * 1000 : 30000;
  int64_t deadline = mono_ms() + tms;
  int in_fd = pin[1], out_fd = pout[0];
  size_t off = 0, cap = 4096, len = 0;
  char *resp = malloc(cap);
  int timed_out = 0;
  if (blen == 0) { close(in_fd); in_fd = -1; }
  while (in_fd >= 0 || out_fd >= 0) {
    int64_t rem = deadline - mono_ms();
    if (rem <= 0) { timed_out = 1; break; }
    struct pollfd pf[2];
    int nf = 0, ii = -1, oi = -1;
    if (in_fd >= 0) { ii = nf; pf[nf++] = (struct pollfd){in_fd, POLLOUT, 0}; }
    if (out_fd >= 0) { oi = nf; pf[nf++] = (struct pollfd){out_fd, POLLIN, 0}; }
    int pr = poll(pf, (nfds_t)nf, rem > 1000 ? 1000 : (int)rem);
    if (pr < 0) { if (errno == EINTR) continue; break; }
    if (pr == 0) continue;
    if (ii >= 0 && pf[ii].revents) {
      if (pf[ii].revents & (POLLERR | POLLHUP | POLLNVAL)) {
        close(in_fd); in_fd = -1;
      } else if (pf[ii].revents & POLLOUT) {
        ssize_t w = write(in_fd, body + off, blen - off);
        if (w > 0) {
          off += (size_t)w;
          if (off >= blen) { close(in_fd); in_fd = -1; }
        } else if (w < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) {
          close(in_fd); in_fd = -1;
        }
      }
    }
    if (oi >= 0 && pf[oi].revents) {
      if (pf[oi].revents & (POLLIN | POLLHUP | POLLERR)) {
        if (resp && len + 4096 > cap) {
          char *nb = realloc(resp, cap *= 2);
          if (!nb) { free(resp); resp = NULL; }
          else resp = nb;
        }
        char sink[4096];
        ssize_t r = resp ? read(out_fd, resp + len, cap - len - 1) : read(out_fd, sink, sizeof sink);
        if (r > 0) {
          if (resp) len += (size_t)r;
        } else if (r == 0 || (r < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) {
          close(out_fd); out_fd = -1;
        }
      } else if (pf[oi].revents & POLLNVAL) {
        close(out_fd); out_fd = -1;
      }
    }
  }
  if (in_fd >= 0) close(in_fd);
  if (out_fd >= 0) close(out_fd);
  int st = 0;
  if (timed_out) {
    kill(pid, SIGKILL);
    while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    free(resp);
    *out_resp = NULL;
    return 124;
  }
  for (;;) {
    pid_t wp = waitpid(pid, &st, WNOHANG);
    if (wp == pid) break;
    if (wp < 0) { if (errno == EINTR) continue; break; }
    int64_t rem = deadline - mono_ms();
    if (rem <= 0) {
      kill(pid, SIGKILL);
      while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
      free(resp);
      *out_resp = NULL;
      return 124;
    }
    poll(NULL, 0, rem > 10 ? 10 : (int)rem);
  }
  if (resp) resp[len] = 0;
  *out_resp = resp;
  return WIFEXITED(st) ? WEXITSTATUS(st) : 125;
}

static void replay_nested(int code) { if (ocap == 3) longjmp(rjb, code == 255 ? 255 : code == 14 ? 14 : 75); }

static void replay_emit(V *s0, V *s1, int chk) {
  tstat_add(&tstat[tid].gen, 1);
  uint64_t rk = cur_succ++;
  if (chk) for (int i = 0; i < NS; i++) if (s1[i] == VNONE) longjmp(rjb, 75);
  int in_cons = !tl_spec.cons || (cons_ph(s1) && acons_ph(s0, s1));
  if (!in_cons) {
    uint32_t w_c[NW ? NW : 1];
    V rs[2 * NS], *cs = s1;
    int pk_ok = !tl_spec.pack || tl_spec.pack(s1, w_c);
    if (!pk_ok && tl_spec.reunbox) {
      memcpy(rs, s1, 2 * (size_t)NS * sizeof(V));
      if (tl_spec.reunbox(rs) && tl_spec.pack(rs, w_c)) { cs = rs; pk_ok = 1; }
    }
    if (!pk_ok) longjmp(rjb, 1);
    if (tl_spec.ninv && PHC(PH_INV, cs, tl_spec.inv(cs)) >= 0) longjmp(rjb, 1);
    if (tl_spec.nact && PHC(PH_ACT, cs, tl_spec.act(s0, cs)) >= 0) longjmp(rjb, 1);
    return;
  }
  int unseen = 1;
  V psb[NS], *ps;
  uint32_t w[NW ? NW : 1];
  w[0] = 0;
  if (!persist_and_pack(s1, psb, &ps, w, 0, 0)) longjmp(rjb, 1);
  if (DISK) { unseen = rk >= dunn || dun[rk]; if (unseen && rk > dk) dshow++; }
  else if (FP_MODE) {
    uint64_t h0, h1;
    shash128_fp(w, NW, &h0, &h1);
    int isnew = fp_insert_only(h0, h1);
    if (isnew) tstat_add(&tstat[tid].nnew, 1);
    unseen = isnew;
    for (uint32_t i = 0; i < rnlate && !unseen; i++)
      if (fp_rlate_h0[i] == h0 && fp_rlate_h1[i] == h1 && !rseen[i]) { rseen[i] = 1; tstat_add(&tstat[tid].nnew, 1); unseen = 1; }
  } else {
    int isnew;
    int64_t idx;
    if (tl_spec.view) {
      uint64_t vm = TL_MARK();
      V vw = tl_persist(v_norm(PHC(PH_VIEW, ps, tl_spec.view(ps))));
      TL_REL0(vm);
      idx = insert_view(w, vw, (uint32_t)head_ix, &isnew);
    } else {
      idx = insert(w, (uint32_t)head_ix, &isnew);
    }
    unseen = isnew;
    for (uint32_t i = 0; i < rnlate && !unseen; i++)
      if (rlate[i] == (uint64_t)idx && !rseen[i]) { rseen[i] = 1; tstat_add(&tstat[tid].nnew, 1); unseen = 1; }
  }
  if (unseen && tl_spec.ninv && PHC(PH_INV, ps, tl_spec.inv(ps)) >= 0) longjmp(rjb, 1);
  if (tl_spec.nact && PHC(PH_ACT, s1, tl_spec.act(s0, s1)) >= 0) longjmp(rjb, 1);
}

static void inv_replay(void) {
  V cur[2 * NS], s1[2 * NS];
  uint64_t p = head_ix;
  const uint32_t *pw = FP_MODE ? fp_buf[fp_cur] + p * NW : DISK ? dreplay_prep(p) : states + p * NW;
  if (!DISK && rnlate) { tstat_sub(&tstat[tid].nnew, rnlate); memset(rseen, 0, rnlate); }
  int sv = ocap;
  ocap = 3;
  tl_nested_hook = replay_nested;
  int r = setjmp(rjb);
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
}

static void init_live_replay(void) {
  V s0[2 * NS];
  int sv = ocap;
  ocap = 3;
  init_replaying = 1;
  tl_nested_hook = replay_nested;
  int r = setjmp(rjb);
#ifdef TLAC_LAZY_FCN
  if (r != 0) { tl_keep_lazy = 0; tl_no_cache = 0; tl_in_init = 0; }
#endif
  if (r == 0) {
    tl_unassigned(s0, NS);
    tl_phase = PH_INIT;
    tl_spec.init(s0);
  }
  tl_nested_hook = NULL;
  init_replaying = 0;
  ocap = sv;
  tl_phase = PH_LIVEINIT;
}

static _Noreturn void finish_error(int rc, int is_so) {
  stats_line();
  fflush(stdout);
  if (is_so) oracle_abort();
  else {
    if (ofp && !odone && !tl_oskip && (in_search || !bfsdone)) {
      fputc('E', ofp);
      if (tl_phase == PH_MAX && tl_phstate) oslots(tl_phstate);
      else if (in_search) opacked(FP_MODE ? fp_buf[fp_cur] + head_ix * NW : DISK ? dread_state(head_ix) : states + head_ix * NW);
      fputc('\n', ofp);
    }
    oracle_end();
  }
  _exit(rc);
}

static _Noreturn void handle_error(int code, const char *msg, int local, int is_so) {
  static int busy;
  if (busy) _exit(75);
  busy = 1;
  tl_flush_hook = NULL;
  volatile int vcode = code;
  atomic_store(&halt, 1);
  V ph_vars[NV ? NV : 1];
  int has_ph_vars = 0;
  int act_tr = 0;
  if (in_search && !is_so && tl_phase == PH_ACT && tl_phstate) {
    act_tr = act_trunc_persist((int64_t)head_ix, tl_phstate, ph_vars, &has_ph_vars);
  }
  int inv_tr = 0;
  if (in_search && !is_so && tl_phase == PH_INV && tl_phstate) {
    if ((uint64_t)head_ix == trunc_ix && vact == trunc_act) inv_tr = 1;
    else if (!BATCH && !DISK && !FP_MODE) {
      inv_tr = act_trunc_persist((int64_t)head_ix, tl_phstate, ph_vars, &has_ph_vars);
    }
  }
  int c_show_tr = in_search && !is_so && tl_phase != PH_LIVE && tl_phase != PH_ACONS && tl_phase != PH_CONS && tl_phase != PH_VIEW && tl_phase != PH_MAX;
  int c_show_s1 = c_show_tr && tl_phstate && (tl_phase == PH_INCOMP || (tl_phase == PH_INV && !inv_tr) || (tl_phase == PH_ACT && !act_tr) || tl_phase == PH_WORK);
  int timed_out = 0;
  const char *nr = getenv("TLAC_NO_REPLAY");
  char sc_buf[8192], *fld[10];
  if (!local && tl_phase != PH_WORK && !(nr && *nr) && read_replay_sidecar(sc_buf, sizeof sc_buf, fld)) {
    char *body = NULL; size_t blen = 0;
    FILE *rf = open_memstream(&body, &blen);
    if (rf) {
      fprintf(rf, "H");
      for (int i = 0; i < NV; i++) fprintf(rf, "\t%s", tl_spec.varnames[i]);
      fprintf(rf, "\nP\t%d\t%d\t%d\n", tl_phase, in_search ? 1 : 0, is_so);
      if (tl_phase == PH_MAX && NMAX > 0) {
        fputc('M', rf);
        for (int i = 0; i < NMAX; i++) fprintf(rf, "\t%s", tl_spec.maxnames[i]);
        fputc('\n', rf);
      }
      void (*sv_nh)(int) = tl_nested_hook;
      tl_nested_hook = ser_abort;
      if (tl_phase == PH_MAX) {
        if (tl_phstate) {
          if (!setjmp(ser_jb)) { fputc('0', rf); fslots(rf, tl_phstate); fputc('\n', rf); }
#ifdef TLAC_LAZY_FCN
          else { tl_keep_lazy = 0; tl_no_cache = 0; }
#endif
        }
      } else if (in_search) {
        if (!setjmp(ser_jb)) {
          V cur[NS];
          unpack(FP_MODE ? fp_buf[fp_cur] + head_ix * NW : DISK ? dread_state(head_ix) : states + head_ix * NW, cur);
          fputc('0', rf); fslots(rf, cur); fputc('\n', rf);
        }
#ifdef TLAC_LAZY_FCN
        else { tl_keep_lazy = 0; tl_no_cache = 0; }
#endif
      } else if (!is_so && tl_phstate && tl_phase != PH_CONST && tl_phase != PH_INIT && tl_phase != PH_NONE) {
        if (!setjmp(ser_jb)) { fputc('0', rf); fslots(rf, tl_phstate); fputc('\n', rf); }
#ifdef TLAC_LAZY_FCN
        else { tl_keep_lazy = 0; tl_no_cache = 0; }
#endif
      }
      if (in_search && !is_so && tl_phstate &&
          (tl_phase == PH_INV || tl_phase == PH_ACT || tl_phase == PH_ACONS || tl_phase == PH_CONS || tl_phase == PH_VIEW)) {
        if (!setjmp(ser_jb)) {
          fputc('1', rf);
          if (has_ph_vars) fvals(rf, ph_vars);
          else fslots(rf, tl_phstate);
          fputc('\n', rf);
        }
#ifdef TLAC_LAZY_FCN
        else { tl_keep_lazy = 0; tl_no_cache = 0; }
#endif
      }
      tl_nested_hook = sv_nh;
      fclose(rf);
    }
    if (body) {
      char *resp = NULL;
      int rrc = invoke_replay(fld, body, blen, &resp);
      free(body);
      if (rrc == 126) {
        free(resp);
        printf("Error: internal error: C errored where TLC did not\n");
        fflush(stdout);
        oracle_abort();
        _exit(6);
      }
      if (rrc == 124) timed_out = 1;
      if (rrc != 124 && rrc != 125 && rrc != 127 && resp && strncmp(resp, "META ", 5) == 0) {
        int osk = 0;
        sscanf(resp, "META %d", &osk);
        char *nl = strchr(resp, '\n'), *p1 = nl ? nl + 1 : "";
        char *sep = strstr(p1, "\x1e\n"), *p3 = sep ? sep + 2 : "";
        size_t p1len = sep ? (size_t)(sep - p1) : strlen(p1);
        if (p1len) {
          fwrite(p1, 1, p1len, stdout);
          if (c_show_tr) {
            printf("Error: The behavior up to this point is:\n");
            if (c_show_s1 && has_ph_vars) print_trace_vars((int64_t)head_ix, ph_vars);
            else print_trace((int64_t)head_ix, c_show_s1 ? tl_phstate : NULL);
          }
          if (*p3) fputs(p3, stdout);
          if (in_search && tl_phase == PH_INV) {
            if (!is_so) inv_replay();
            else if (!DISK && rnlate) tstat_sub(&tstat[tid].nnew, rnlate);
          } else if (!in_search && tl_phase == PH_LIVEINIT && !is_so) {
            init_live_replay();
          }
          if (osk) tl_oskip = 1;
          free(resp);
          finish_error(rrc, is_so);
        }
      }
      free(resp);
    }
  }
  if (local || tl_phase == PH_WORK) printf("Error: %s\n", msg);
  else if (timed_out) printf("Error: %s (replay timed out)\n", msg);
  else printf("Error: %s (replay unavailable)\n", msg);
  if (c_show_tr) {
    printf("Error: The behavior up to this point is:\n");
    if (c_show_s1 && has_ph_vars) print_trace_vars((int64_t)head_ix, ph_vars);
    else print_trace((int64_t)head_ix, c_show_s1 ? tl_phstate : NULL);
  }
  if (in_search && tl_phase == PH_INV) {
    if (!is_so) inv_replay();
    else if (!DISK && rnlate) tstat_sub(&tstat[tid].nnew, rnlate);
  } else if (!in_search && tl_phase == PH_LIVEINIT && !is_so) {
    init_live_replay();
  }
  int c = vcode;
  finish_error((local || tl_phase == PH_WORK) ? (c > 0 && c != 175 && c != 256 ? c : 75) : (c == 14 ? 14 : 75), is_so);
}

static void on_error(int code, const char *msg, int local) {
  handle_error(code, msg, local, 0);
}

static _Noreturn void tl_fail_so(void) {
  if (tl_flush_hook) tl_flush_hook();
  tl_err_lock();
  fflush(stdout);
  handle_error(75, "StackOverflowError", 0, 1);
}

static _Noreturn void violated_inv(int k, int64_t idx, const V *extra) {
  tl_err_lock();
  V want[NV ? NV : 1];
  int has_want = 0;
  int tr = ((uint64_t)idx == trunc_ix && vact == trunc_act) || (!BATCH && !DISK && extra && idx >= 0 && act_trunc_persist(idx, extra, want, &has_want));
  printf("Error: Invariant %s is violated.\n", tl_spec.invnames[k]);
  printf("Error: The behavior up to this point is:\n");
  if (has_want) print_trace_vars(idx, tr ? NULL : want);
  else print_trace(idx, tr ? NULL : extra);
  if (ofp && !odone) {
    fprintf(ofp, "V\t%d", k);
    if (has_want) ovals(want); else oslots(extra);
    fputc('\n', ofp);
  }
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
  V b[NV ? NV : 1];
  if (tl_spec.boxall) tl_spec.boxall(s1, b);
  else if (NV) memcpy(b, s1, (size_t)NV * sizeof(V));
  for (int i = 0; i < NV; i++) {
    V bi = (b[i] != VNONE && b[i] != VOOT) ? tl_persist(b[i]) : b[i];
    if (bi != ap_want[i]) {
      if (bi != VNONE && bi != VOOT && ap_want[i] != VNONE && ap_want[i] != VOOT &&
          VK(bi) == K_LAZY && VK(ap_want[i]) == K_SET)
        bi = tl_persist(tl_force_fin_lazy(b[i]));
      if (bi != ap_want[i]) return;
    }
  }
  if (!ap_match_act) ap_match_act = tl_actseq;
}

static int act_trunc_vars(int64_t from, const V *want_vars) {
  V want[NV ? NV : 1], cur[2 * NS + 1], s1[2 * NS + 1];
  const uint32_t *pw = FP_MODE ? fp_buf[fp_cur] + (uint64_t)from * NW : DISK ? dread_state((uint64_t)from) : states + (uint64_t)from * NW;
  uint64_t m = TL_MARK();
  size_t tm = tmp_mark();
  int sv_ocap = ocap, sv_ph = tl_phase, sv_tr = tl_transient;
  void (*sv_nh)(int) = tl_nested_hook;
  void (*sv_fh)(void) = tl_flush_hook;
  uint32_t sv_aseq = tl_actseq;
#ifdef TLAC_LAZY_FCN
  int sv_kl = tl_keep_lazy, sv_nc = tl_no_cache;
  tl_keep_lazy = 0;
  tl_no_cache = 0;
#endif
  ap_want = want;
  ap_match_act = 0;
  ocap = 4;
  tl_transient = 1;
  tl_nested_hook = ap_nested;
  tl_flush_hook = NULL;
  int r = setjmp(rjb);
  if (r == 0) {
    for (int i = 0; i < NV; i++)
      want[i] = (want_vars[i] != VNONE && want_vars[i] != VOOT) ? tl_persist(want_vars[i]) : want_vars[i];
    unpack(pw, cur);
    memset(s1, 0xFF, (size_t)(2 * NS) * sizeof(V));
    tl_actseq = 0;
    tl_ep_reset();
    tl_phase = PH_NEXT;
    tl_spec.next(cur, s1);
  }
#ifdef TLAC_LAZY_FCN
  tl_keep_lazy = sv_kl;
  tl_no_cache = sv_nc;
#endif
  tl_nested_hook = sv_nh;
  tl_flush_hook = sv_fh;
  ocap = sv_ocap;
  tl_phase = sv_ph;
  tl_transient = sv_tr;
  tl_actseq = sv_aseq;
  ap_want = NULL;
  tmp_release(tm);
  TL_REL0(m);
  return r == 2 ? 0 : r;
}

static int act_trunc_persist(int64_t from, const V *to, V *out_vars, int *out_ok) {
  uint64_t m = TL_MARK();
  size_t tm = tmp_mark();
  int sv_tr = tl_transient;
  void (*sv_nh)(int) = tl_nested_hook;
#ifdef TLAC_LAZY_FCN
  int sv_kl = tl_keep_lazy, sv_nc = tl_no_cache;
  tl_keep_lazy = 0;
  tl_no_cache = 0;
#endif
  tl_nested_hook = ser_abort;
  int r = setjmp(ser_jb);
  if (r == 0) {
    if (tl_spec.boxall) tl_spec.boxall(to, out_vars);
    else if (NV) memcpy(out_vars, to, (size_t)NV * sizeof(V));
    for (int i = 0; i < NV; i++)
      if (out_vars[i] != VNONE && out_vars[i] != VOOT)
        out_vars[i] = tl_persist(out_vars[i]);
  }
  int ok = (r == 0);
  tl_nested_hook = sv_nh;
  tl_transient = sv_tr;
#ifdef TLAC_LAZY_FCN
  tl_keep_lazy = sv_kl;
  tl_no_cache = sv_nc;
#endif
  tmp_release(tm);
  TL_REL0(m);
  if (out_ok) *out_ok = ok;
  return ok ? act_trunc_vars(from, out_vars) : 0;
}

static _Noreturn void violated_act(int k, int64_t from, const V *to) {
  tl_err_lock();
  V want[NV ? NV : 1];
  int has_want = 0;
  int tr = act_trunc_persist(from, to, want, &has_want);
  printf("Error: Action property %s is violated.\n", tl_spec.actnames[k]);
  printf("Error: The behavior up to this point is:\n");
  if (has_want) print_trace_vars(from, tr ? NULL : want);
  else print_trace(from, tr ? NULL : to);
  if (ofp && !odone) {
    fprintf(ofp, "A\t%d", k);
    opacked(DISK ? dread_state((uint64_t)from) : states + (uint64_t)from * NW);
    if (has_want) ovals(want); else oslots(to);
    fputc('\n', ofp);
  }
  finish(13);
}

enum { LV_NONE = 0, LV_INV = 1, LV_ACT = 2, LV_DEAD = 3, LV_INITPROP = 4 };
typedef struct {
  int kind;
  int prop;
  int is_outside;
  uint64_t fp0, fp1;
  uint64_t pfp0, pfp1;
  int64_t from;
  V *vals;
} lvl_viol_t;
static _Atomic uint64_t lvl_best_pri = UINT64_MAX;
static atomic_int lvl_viol_lk;
static lvl_viol_t lvl_viol;

static void state_fp_vars(const V *b, uint64_t *fp0, uint64_t *fp1) {
  uint64_t h0 = 0x84222325cbf29ce4ull, h1 = 0x9e3779b97f4a7c15ull;
  for (int i = 0; i < NV; i++) tl_vhash(b[i], &h0, &h1);
  *fp0 = h0;
  *fp1 = h1;
}

static void state_fp_parent(int64_t from, uint64_t *pfp0, uint64_t *pfp1) {
  if (from < 0) { *pfp0 = 0; *pfp1 = 0; return; }
  uint64_t m = TL_MARK();
  V ps[NS ? NS : 1];
  if (FP_MODE) unpack(fp_buf[fp_cur] + (uint64_t)from * NW, ps);
  else if (DISK) dread_parent((uint64_t)from, ps);
  else unpack(states + (uint64_t)from * NW, ps);
  if (tl_spec.boxall) {
    V pb[NV ? NV : 1];
    tl_spec.boxall(ps, pb);
    state_fp_vars(pb, pfp0, pfp1);
  } else {
    state_fp_vars(ps, pfp0, pfp1);
  }
  TL_REL0(m);
}

static inline int lvl_viol_better(uint64_t pri, uint64_t fp0, uint64_t fp1, uint64_t pfp0, uint64_t pfp1) {
  if (!lvl_viol.kind) return 1;
  uint64_t cur_pri = ((uint64_t)lvl_viol.kind << 32) | (uint32_t)lvl_viol.prop;
  if (pri != cur_pri) return pri < cur_pri;
  if (fp0 != lvl_viol.fp0) return fp0 < lvl_viol.fp0;
  if (fp1 != lvl_viol.fp1) return fp1 < lvl_viol.fp1;
  if (pfp0 != lvl_viol.pfp0) return pfp0 < lvl_viol.pfp0;
  return pfp1 < lvl_viol.pfp1;
}

static __attribute__((noinline)) void lvl_viol_record_vars(int kind, int prop, int is_outside, int64_t from, const V *b) {
  uint64_t pri = ((uint64_t)kind << 32) | (uint32_t)prop;
  if (pri > atomic_load_explicit(&lvl_best_pri, memory_order_relaxed)) return;
  uint64_t fp0 = 0, fp1 = 0, pfp0 = 0, pfp1 = 0;
  state_fp_vars(b, &fp0, &fp1);
  if (kind != LV_DEAD && from >= 0) state_fp_parent(from, &pfp0, &pfp1);
  lock(&lvl_viol_lk);
  int win = lvl_viol_better(pri, fp0, fp1, pfp0, pfp1);
  unlock(&lvl_viol_lk);
  if (!win) return;
  V pb[NV ? NV : 1];
  if (kind != LV_DEAD) {
    for (int i = 0; i < NV; i++) pb[i] = tl_persist(b[i]);
  }
  lock(&lvl_viol_lk);
  if (lvl_viol_better(pri, fp0, fp1, pfp0, pfp1)) {
    lvl_viol.kind = kind;
    lvl_viol.prop = prop;
    lvl_viol.is_outside = is_outside;
    lvl_viol.fp0 = fp0;
    lvl_viol.fp1 = fp1;
    lvl_viol.pfp0 = pfp0;
    lvl_viol.pfp1 = pfp1;
    lvl_viol.from = from;
    if (kind != LV_DEAD && NV) memcpy(lvl_viol.vals, pb, (size_t)NV * sizeof(V));
    atomic_store_explicit(&lvl_best_pri, pri, memory_order_relaxed);
  }
  unlock(&lvl_viol_lk);
}

static __attribute__((noinline)) void lvl_viol_record_slots(int kind, int prop, int is_outside, int64_t from, const V *s) {
  uint64_t pri = ((uint64_t)kind << 32) | (uint32_t)prop;
  if (pri > atomic_load_explicit(&lvl_best_pri, memory_order_relaxed)) return;
  uint64_t m = TL_MARK();
  if (tl_spec.boxall) {
    V b[NV ? NV : 1];
    tl_spec.boxall(s, b);
    lvl_viol_record_vars(kind, prop, is_outside, from, b);
  } else {
    lvl_viol_record_vars(kind, prop, is_outside, from, s);
  }
  TL_REL0(m);
}

static _Noreturn void lvl_viol_report(void) {
  tl_err_lock();
  static int reported;
  if (reported) for (;;) pause();
  reported = 1;
  tl_flush_hook = NULL;
  atomic_store(&halt, 1);
  lvl_viol_t v = lvl_viol;
  if (v.from < 0) {
    if (v.kind == LV_INV) {
      printf("Error: Invariant %s is violated by the initial state:\n", tl_spec.invnames[v.prop]);
      print_vars(0, v.vals, 1);
      if (ofp && !odone) { fprintf(ofp, "V\t%d", v.prop); ovals(v.vals); fputc('\n', ofp); }
      finish(12);
    }
    printf("Error: Property %s is violated by the initial state:\n", tl_spec.initnames[v.prop]);
    print_vars(0, v.vals, 1);
    if (ofp && !odone) { fprintf(ofp, "P\t%d", v.prop); ovals(v.vals); fputc('\n', ofp); }
    finish(13);
  }
  tl_transient_begin();
  if (v.kind == LV_INV) {
    int tr = !v.is_outside && act_trunc_vars(v.from, v.vals);
    printf("Error: Invariant %s is violated.\n", tl_spec.invnames[v.prop]);
    printf("Error: The behavior up to this point is:\n");
    print_trace_vars(v.from, tr ? NULL : v.vals);
    if (ofp && !odone) { fprintf(ofp, "V\t%d", v.prop); ovals(v.vals); fputc('\n', ofp); }
    finish(12);
  }
  if (v.kind == LV_ACT) {
    int tr = act_trunc_vars(v.from, v.vals);
    printf("Error: Action property %s is violated.\n", tl_spec.actnames[v.prop]);
    printf("Error: The behavior up to this point is:\n");
    print_trace_vars(v.from, tr ? NULL : v.vals);
    if (ofp && !odone) { fprintf(ofp, "A\t%d", v.prop); opacked(DISK ? dread_state((uint64_t)v.from) : states + (uint64_t)v.from * NW); ovals(v.vals); fputc('\n', ofp); }
    finish(13);
  }
  printf("Error: Deadlock reached.\n");
  printf("Error: The behavior up to this point is:\n");
  print_trace_vars(v.from, NULL);
  if (ofp && !odone) { fputc('D', ofp); opacked(DISK ? dread_state((uint64_t)v.from) : states + (uint64_t)v.from * NW); fputc('\n', ofp); }
  finish(11);
}

static inline uint64_t calc_chunk(uint64_t n) {
  uint64_t c = n / ((uint64_t)NT * 4u);
  if (c < 1u) c = 1u;
  if (c > 256u) c = 256u;
  return c;
}

static void eflush(int trunc);

static void outside(const V *s, int init, int out) {
  if (!init && !DISK) eflush(0);
  uint64_t m = TL_MARK();
  V b[NV ? NV : 1];
  tl_spec.boxall(s, b);
  if (!out) {
    if (tl_spec.view) {
      uint64_t vm = TL_MARK();
      (void)tl_persist(v_norm(PHC(PH_VIEW, s, tl_spec.view((V *)s))));
      TL_REL0(vm);
    }
    tstat_add(&tstat[tid].nnew, 1);
    dshow += DISK;
  }
  rnlate = 0;
  int k = PHC(PH_INV, s, tl_spec.invb(b));
  if (k < 0) tl_fail(75, "a state outside the types derived from the invariants satisfies the invariants");
  if (DISK && dimm) {
    tl_err_lock();
    if (ofp && !odone) { fprintf(ofp, "V\t%d", k); ovals(b); fputc('\n', ofp); }
    if (init) {
      printf("Error: Invariant %s is violated by the initial state:\n", tl_spec.invnames[k]);
      print_vars(0, b, 1);
      finish(12);
    }
    printf("Error: Invariant %s is violated.\n", tl_spec.invnames[k]);
    printf("Error: The behavior up to this point is:\n");
    print_trace((int64_t)head_ix, NULL);
    print_vars(dtl + 2, b, 0);
    finish(12);
  }
  lvl_viol_record_vars(LV_INV, k, 1, init ? -1 : (int64_t)head_ix, b);
  TL_REL0(m);
}

static __attribute__((noinline)) void bflush_invc(const uint64_t *nw_ix, const uint32_t *nact, uint32_t nn, int nw) {
  uint64_t hx = head_ix;
#ifdef TLAC_LAZY_FCN
  int sv_al = tl_any_lazy;
  uint64_t sv_lm = tl_lazy_min;
  tl_any_lazy = 0;
  tl_lazy_min = UINT64_MAX;
#endif
  for (uint32_t i = 0; i < nn; i++) {
    V st[2 * NS], pst[2 * NS];
    uint64_t ix = nw_ix[i];
    uint32_t par = parent[ix];
    unpack(states + ix * (uint64_t)nw, st);
    head_ix = par;
    rlate = nw_ix + i + 1;
    rnlate = nn - 1 - i;
    vact = nact[i];
    uint64_t m = TL_MARK();
    int k;
    if (par != 0xFFFFFFFFu && (!tl_spec.nsym || parent[par] != 0xFFFFFFFFu)) {
      unpack(states + (uint64_t)par * (uint64_t)nw, pst);
      k = PHC(PH_INV, st, tl_spec.invc(st, pst));
    } else {
      k = PHC(PH_INV, st, tl_spec.inv(st));
    }
    if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_INV, k, 0, (int64_t)par, st);
    else if (NMAX) max_eval(st, (int64_t)ix);
    TL_REL0(m);
  }
#ifdef TLAC_LAZY_FCN
  tl_any_lazy = sv_al;
  tl_lazy_min = sv_lm;
#endif
  head_ix = hx;
}

static inline __attribute__((always_inline)) void bflush_nw(int nw) {
  uint32_t n = bn;
  if (!n) return;
  bn = 0;
  vtab_t *tb[BK];
  vbucket_t *bk0[BK];
  for (uint32_t i = 0; i < n; i++) {
    uint64_t h = bh[i];
    tb[i] = atomic_load_explicit(&vtabs[(h >> 40) & (NSHARD - 1)], memory_order_acquire);
    if (tb[i]) {
      vbucket_t *bk = &tb[i]->b[vb_index(h, tb[i]->nb)];
      bk0[i] = bk;
      __builtin_prefetch((const void *)bk);
    } else {
      bk0[i] = NULL;
    }
  }
  for (uint32_t i = 0; i < n; i++) {
    vbucket_t *bk = bk0[i];
    if (!bk) continue;
    uint64_t h = bh[i];
    uint64_t w0 = atomic_load_explicit(&bk->c0, memory_order_acquire);
    uint64_t w1 = atomic_load_explicit(&bk->c1, memory_order_acquire);
    uint32_t m = vb_match_mask(w0, w1, (uint8_t)(0x80u | (h >> 57)));
    if (m) {
      uint32_t e = atomic_load_explicit(&bk->tab[__builtin_ctz(m)], memory_order_relaxed);
      const uint32_t *sp = states + (uint64_t)(e - 1) * (uint64_t)nw;
      __builtin_prefetch(sp);
      if (nw > 16) __builtin_prefetch(sp + 16);
    }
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
    vact = nact[i];
    uint64_t m = TL_MARK();
    int k = PHC(PH_INV, st, tl_spec.inv(st));
    if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_INV, k, 0, (int64_t)parent[ix], st);
    else if (NMAX) max_eval(st, (int64_t)ix);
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

static void fp_max_eval(const V *s, int64_t ix, int lvl, const uint32_t *w) {
  int64_t r[NMAX];
  PHC(PH_MAX, s, (tl_spec.maxv((V *)s, r), 0));
  for (int k = 0; k < NMAX; k++) {
    uint64_t p = ((uint64_t)((uint32_t)r[k] ^ 0x80000000u) << 32) | (uint32_t)~(uint64_t)lvl;
    if (p <= atomic_load_explicit(&mx[k].best, memory_order_relaxed)) continue;
    lock(&mxlk);
    if (p > atomic_load_explicit(&mx[k].best, memory_order_relaxed)) {
      fp_mx[k].set = 1;
      fp_mx[k].val = (int32_t)r[k];
      fp_mx[k].lvl = lvl;
      fp_mx[k].ref = ix;
      if (NW) memcpy(fp_mx[k].w, w, (size_t)NW * 4u);
      atomic_store_explicit(&mx[k].best, p, memory_order_relaxed);
    }
    unlock(&mxlk);
  }
}

static void fp_replay_emit(V *s0, V *s1, int chk) {
  (void)s0; (void)chk;
  uint64_t k = cur_succ++;
  if (k != fp_want_k) return;
  V psb[NS ? NS : 1];
  if (!persist_and_pack(s1, psb, NULL, fp_got_w, 0, 0)) {
    in_search = 0;
    tl_fail(75 | TL_LOCAL, "TLAC_FP: trace replay pack failed");
  }
  fp_got_ok = 1;
  longjmp(fp_rjb, 1);
}

static void fp_print_trace(int64_t last, int last_lvl, const V *extra_slots, const V *extra_vars) {
  if (fp_replaying) return;
  int sv_is = in_search;
  in_search = 0;
#ifdef TLAC_LAZY_FCN
  int sv_kl = tl_keep_lazy, sv_nc = tl_no_cache;
  tl_keep_lazy = 0;
  tl_no_cache = 0;
#endif
  if (last < 0) {
    if (extra_slots) print_state(1, extra_slots, 1);
    else if (extra_vars) print_vars(1, extra_vars, 1);
  } else if (last_lvl == 0) {
    uint32_t dummy = 0;
    const uint32_t *base0 = fp_init_states ? fp_init_states : fp_buf[0];
    const uint32_t *w0 = NW ? base0 + (uint64_t)last * (uint64_t)NW : &dummy;
    print_packed(1, w0, 1);
    if (extra_slots) print_state(2, extra_slots, 0);
    else if (extra_vars) print_vars(2, extra_vars, 0);
  } else if (fp_notrace) {
    printf("(trace reconstruction disabled by TLAC_FP_NOTRACE=1; depth %d)\n", last_lvl);
    if (last_lvl == (int)lvl_depth) {
      uint32_t dummy = 0;
      const uint32_t *wl = NW ? fp_buf[fp_cur] + (uint64_t)last * (uint64_t)NW : &dummy;
      print_packed(last_lvl + 1, wl, 0);
    }
    if (extra_slots) print_state(last_lvl + 2, extra_slots, 0);
    else if (extra_vars) print_vars(last_lvl + 2, extra_vars, 0);
  } else {
    fp_replaying = 1;
    char *extra_buf = NULL;
    size_t extra_len = 0;
    if (extra_slots || extra_vars) {
      FILE *ef = open_memstream(&extra_buf, &extra_len);
      if (!ef) { perror("open_memstream"); exit(75); }
      if (extra_slots) fprint_state(ef, last_lvl + 2, extra_slots, 0);
      else fprint_vars(ef, last_lvl + 2, extra_vars, 0);
      fclose(ef);
    }
    uint32_t *steps = malloc((size_t)(last_lvl + 1) * sizeof(uint32_t));
    if (!steps) { perror("malloc"); exit(75); }
    uint64_t pos = (uint64_t)last;
    for (int t = last_lvl; t >= 1; t--) {
      uint64_t rec;
      if (t > fp_flushed_lvl) {
        rec = fp_tr_buf[pos];
      } else {
        fp_tr_pread(&rec, sizeof rec, (fp_lvl_off[t] + pos) * sizeof(uint64_t));
      }
      steps[t] = (uint32_t)(rec & 0xFFFFFFu);
      pos = rec >> 24;
    }
    uint32_t cur_w[NW ? NW : 1], got_w[NW ? NW : 1];
    cur_w[0] = 0; got_w[0] = 0;
    const uint32_t *base0 = fp_init_states ? fp_init_states : fp_buf[0];
    if (NW) memcpy(cur_w, base0 + pos * (uint64_t)NW, (size_t)NW * 4u);
    print_packed(1, cur_w, 1);
    int sv_ocap = ocap, sv_ph = tl_phase, sv_tr = tl_transient;
    void (*sv_nh)(int) = tl_nested_hook;
    void (*sv_fh)(void) = tl_flush_hook;
    uint32_t sv_aseq = tl_actseq;
    tl_nested_hook = NULL;
    tl_flush_hook = NULL;
    tl_transient = 1;
    V cur[2 * NS + 1], s1[2 * NS + 1];
    for (int t = 1; t <= last_lvl; t++) {
      uint64_t m = TL_MARK();
      size_t tm = tmp_mark();
      tl_ep_reset();
      unpack(cur_w, cur);
      memset(s1, 0xFF, (size_t)(2 * NS) * sizeof(V));
      cur_succ = 0;
      fp_want_k = steps[t];
      fp_got_w = got_w;
      fp_got_ok = 0;
      ocap = 5;
      tl_actseq = 0;
      tl_phase = PH_NEXT;
      int r = setjmp(fp_rjb);
#ifdef TLAC_LAZY_FCN
      if (r != 0) { tl_keep_lazy = 0; tl_no_cache = 0; }
#endif
      if (r == 0) tl_spec.next(cur, s1);
      ocap = sv_ocap;
      tmp_release(tm);
      TL_REL0(m);
      if (!fp_got_ok) {
        in_search = 0;
        tl_fail(75 | TL_LOCAL, "TLAC_FP: trace reconstruction failed");
      }
      print_packed(t + 1, got_w, 0);
      if (NW) memcpy(cur_w, got_w, (size_t)NW * 4u);
    }
    tl_nested_hook = sv_nh;
    tl_flush_hook = sv_fh;
    tl_transient = sv_tr;
    tl_actseq = sv_aseq;
    ocap = sv_ocap;
    tl_phase = sv_ph;
    fp_replaying = 0;
    if (extra_buf) {
      if (extra_len) fwrite(extra_buf, 1, extra_len, stdout);
      free(extra_buf);
    }
    free(steps);
  }
#ifdef TLAC_LAZY_FCN
  tl_keep_lazy = sv_kl;
  tl_no_cache = sv_nc;
#endif
  in_search = sv_is;
}

static void fp_max_print(void) {
  lock(&mxlk);
  for (int k = 0; k < NMAX; k++) {
    if (!fp_mx[k].set) continue;
    printf("Maximum of %s: %d%s\n", tl_spec.maxnames[k], (int)fp_mx[k].val, bfsdone ? "" : " (lower bound)");
    if (fp_mx[k].lvl == 0) {
      print_packed(1, fp_mx[k].w, 1);
    } else if (fp_notrace) {
      printf("(trace reconstruction disabled by TLAC_FP_NOTRACE=1; depth %d)\n", fp_mx[k].lvl);
      print_packed(fp_mx[k].lvl + 1, fp_mx[k].w, 0);
    } else {
      fp_print_trace(fp_mx[k].ref, fp_mx[k].lvl, NULL, NULL);
    }
  }
  unlock(&mxlk);
}

static __attribute__((noinline)) void fp_bflush_invc(const uint64_t *nw_ix, const uint32_t *npar, const uint32_t *nact,
                                                     const uint64_t *nh0, const uint64_t *nh1, uint32_t nn, int nw) {
  uint64_t hx = head_ix;
  const uint32_t *cur = fp_buf[fp_cur];
  const uint32_t *nxt = fp_buf[fp_cur ^ 1];
#ifdef TLAC_LAZY_FCN
  int sv_al = tl_any_lazy;
  uint64_t sv_lm = tl_lazy_min;
  tl_any_lazy = 0;
  tl_lazy_min = UINT64_MAX;
#endif
  for (uint32_t i = 0; i < nn; i++) {
    V st[2 * NS], pst[2 * NS];
    uint64_t ix = nw_ix[i];
    uint32_t par = npar[i];
    unpack(nxt + ix * (uint64_t)nw, st);
    head_ix = par;
    fp_rlate_h0 = nh0 + i + 1;
    fp_rlate_h1 = nh1 + i + 1;
    rnlate = nn - 1 - i;
    vact = nact[i];
    uint64_t m = TL_MARK();
    int k;
    if (!tl_spec.nsym || lvl_depth > 0) {
      unpack(cur + (uint64_t)par * (uint64_t)nw, pst);
      k = PHC(PH_INV, st, tl_spec.invc(st, pst));
    } else {
      k = PHC(PH_INV, st, tl_spec.inv(st));
    }
    if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_INV, k, 0, (int64_t)par, st);
    else if (NMAX) fp_max_eval(st, (int64_t)ix, (int)lvl_depth + 1, nxt + ix * (uint64_t)nw);
    TL_REL0(m);
  }
#ifdef TLAC_LAZY_FCN
  tl_any_lazy = sv_al;
  tl_lazy_min = sv_lm;
#endif
  head_ix = hx;
}

static inline __attribute__((always_inline)) void fp_bflush_nw(int nw) {
  uint32_t n = bn;
  if (!n) return;
  bn = 0;
  fptab_t *tb[BK];
  for (uint32_t i = 0; i < n; i++) {
    uint64_t h0 = bh[i];
    tb[i] = atomic_load_explicit(&fp_vtabs[(h0 >> 40) & (NSHARD - 1)], memory_order_acquire);
    if (tb[i]) __builtin_prefetch((const void *)&tb[i]->b[((uint64_t)(uint32_t)h0 * tb[i]->nb) >> 32]);
  }
  uint64_t nw_ix[BK];
  uint32_t npar[BK], nact[BK], nn = 0;
  uint64_t nh0[BK], nh1[BK];
  uint32_t *nxt = fp_buf[fp_cur ^ 1];
  for (uint32_t i = 0; i < n; i++) {
    uint64_t h0 = bh[i], h1 = bh1[i], slot = 0;
    if (tb[i] && fp_probe(tb[i], h0, h1, &slot)) continue;
    atomic_int *lk = &shards[(h0 >> 40) & (NSHARD - 1)].lk;
    fptab_t *ro = NULL;
    uint64_t rb = 0;
    lock(lk);
    int isnew = fp_insert_locked(h0, h1, tb[i], slot, &ro, &rb);
    unlock(lk);
    if (ro) tl_retire(ro, rb);
    if (!isnew) continue;
    if (__builtin_expect(ch_cur == ch_end, 0)) fp_alloc_chunk();
    uint64_t idx = ch_cur++;
    tstat_add(&tstat[tid].nnew, 1);
    const uint32_t *w = bw + (size_t)i * (size_t)nw;
    if (nw == 2) memcpy(nxt + idx * 2, w, 8);
    else if (nw == 4) memcpy(nxt + idx * 4, w, 16);
    else if (nw == 3) { memcpy(nxt + idx * 3, w, 8); nxt[idx * 3 + 2] = w[2]; }
    else if (nw == 1) nxt[idx] = w[0];
    else if (nw) memcpy(nxt + idx * (uint64_t)nw, w, (size_t)nw * 4u);
    if (!fp_notrace) fp_tr_buf[idx] = ((uint64_t)bpr[i] << 24) | (uint64_t)bsucc[i];
    npar[nn] = bpr[i];
    nact[nn] = bact[i];
    nh0[nn] = h0;
    nh1[nn] = h1;
    nw_ix[nn++] = idx;
  }
  if (!nn || !(tl_spec.ninv || NMAX)) return;
  if (tl_spec.invc) { fp_bflush_invc(nw_ix, npar, nact, nh0, nh1, nn, nw); return; }
  uint64_t hx = head_ix;
  for (uint32_t i = 0; i < nn; i++) {
    V st[2 * NS];
    uint64_t ix = nw_ix[i];
    unpack(nxt + ix * (uint64_t)nw, st);
    head_ix = npar[i];
    fp_rlate_h0 = nh0 + i + 1;
    fp_rlate_h1 = nh1 + i + 1;
    rnlate = nn - 1 - i;
    vact = nact[i];
    uint64_t m = TL_MARK();
    int k = PHC(PH_INV, st, tl_spec.inv(st));
    if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_INV, k, 0, (int64_t)npar[i], st);
    else if (NMAX) fp_max_eval(st, (int64_t)ix, (int)lvl_depth + 1, nxt + ix * (uint64_t)nw);
    TL_REL0(m);
  }
  head_ix = hx;
}

static void fp_bflush_1(void) { fp_bflush_nw(1); }
static void fp_bflush_2(void) { fp_bflush_nw(2); }
static void fp_bflush_3(void) { fp_bflush_nw(3); }
static void fp_bflush_4(void) { fp_bflush_nw(4); }
static void fp_bflush_g(void) { fp_bflush_nw(NW); }

static void eflush(int trunc) {
  if (FP_MODE) {
    if (!in_search || !bn || ocap != 6) return;
    uint64_t hx = head_ix;
    if (trunc && !no_trunc) { trunc_ix = hx; trunc_act = tl_actseq; }
    fp_bflush();
    trunc_ix = UINT64_MAX;
    head_ix = hx;
    return;
  }
  if (!BATCH || !in_search || !bn || ocap) return;
  uint64_t hx = head_ix;
  if (trunc && !no_trunc) { trunc_ix = hx; trunc_act = tl_actseq; }
  bflush();
  trunc_ix = UINT64_MAX;
  head_ix = hx;
}

static void on_fail(void) {
  eflush(1);
  if (atomic_load_explicit(&lvl_best_pri, memory_order_relaxed) != UINT64_MAX) lvl_viol_report();
}

static void close_chunk(void) {
  for (uint64_t i = ch_cur; i < ch_end; i++) parent[i] = HOLE;
  ch_cur = ch_end = 0;
}

void tl_emit_init(V *s0) {
  tstat_add(&tstat[tid].gen, 1);
  for (int i = 0; i < NS; i++) if (s0[i] == VNONE) tl_fail(256, "current state is not a legal state");
#ifdef TLAC_LAZY_FCN
  int sv_ii = tl_in_init;
  tl_in_init = 0;
  for (int i = 0; i < NS; i++) if ((!tl_spec.typed || !tl_spec.typed[i]) && (s0[i] & VT) && s0[i] != VOOT) s0[i] = tl_persist(s0[i]);
#endif
  int out = tl_spec.cons && !PHC(PH_CONS, s0, tl_spec.cons(s0));
  if (!out && !ALL_TYPED) {
    for (int i = 0; i < NS; i++)
      if ((!tl_spec.typed || !tl_spec.typed[i]) && s0[i] != VOOT) s0[i] = tl_persist(tl_norm_state(s0[i]));
  }
  uint32_t w[NW ? NW : 1];
  w[0] = 0;
  int pk = pack_canon(s0, w, 0);
  if (!pk && tl_spec.reunbox && tl_spec.reunbox(s0)) {
    if (!out && !ALL_TYPED) {
      for (int i = 0; i < NS; i++)
        if ((!tl_spec.typed || !tl_spec.typed[i]) && s0[i] != VOOT) s0[i] = tl_persist(tl_norm_state(s0[i]));
    }
    pk = pack_canon(s0, w, 0);
  }
  if (!pk) {
    if (init_replaying) longjmp(rjb, 1);
    outside(s0, 1, out);
#ifdef TLAC_LAZY_FCN
    tl_in_init = sv_ii;
#endif
    return;
  }
  int isnew = 1;
  int64_t ix = 0;
  if (!out) {
    if (FP_MODE) {
      ix = fp_insert_init(w, &isnew);
    } else if (tl_spec.view) {
      uint64_t vm = TL_MARK();
      V vw = tl_persist(v_norm(PHC(PH_VIEW, s0, tl_spec.view(s0))));
      TL_REL0(vm);
      ix = insert_view(w, vw, 0xFFFFFFFFu, &isnew);
    } else {
      ix = insert(w, 0xFFFFFFFFu, &isnew);
    }
  }
  if (!isnew) {
    if (init_replaying) {
      if (PHC(PH_INV, s0, tl_spec.inv(s0)) >= 0) longjmp(rjb, 1);
      if (PHC(PH_INITPROP, s0, tl_spec.initprop(s0)) >= 0) longjmp(rjb, 1);
    }
#ifdef TLAC_LAZY_FCN
    tl_in_init = sv_ii;
#endif
    return;
  }
  if (LIVE && !out) PHC(PH_LIVEINIT, s0, (live_init((uint64_t)ix, s0), 0));
  int k = PHC(PH_INV, s0, tl_spec.inv(s0));
  if (k >= 0) {
    if (init_replaying) longjmp(rjb, 1);
    lvl_viol_record_slots(LV_INV, k, 0, -1, s0);
#ifdef TLAC_LAZY_FCN
    tl_in_init = sv_ii;
#endif
    return;
  }
  k = PHC(PH_INITPROP, s0, tl_spec.initprop(s0));
  if (k >= 0) {
    if (init_replaying) longjmp(rjb, 1);
    lvl_viol_record_slots(LV_INITPROP, k, 0, -1, s0);
#ifdef TLAC_LAZY_FCN
    tl_in_init = sv_ii;
#endif
    return;
  }
  if (init_replaying) {
#ifdef TLAC_LAZY_FCN
    tl_in_init = sv_ii;
#endif
    return;
  }
  if (NMAX && !out) {
    if (FP_MODE) fp_max_eval(s0, ix, 0, w);
    else max_eval(s0, ix);
  }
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
  if (NW <= 4) {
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
  uint32_t slot = (uint32_t)h & rflt_wm;
  uint64_t bit = 1ull << (slot & 63u);
  uint64_t *vp = &rflt_v[slot >> 6];
  uint32_t *p = rflt_ww + (size_t)slot * (size_t)NW;
  if ((*vp & bit) && rflt_wh[slot] == h && st_eq_nw(p, w, NW)) return 1;
  rflt_wh[slot] = h;
  memcpy(p, w, (size_t)NW * 4u);
  *vp |= bit;
  return 0;
}

static inline int cons_ph(V *s1) {
  int p = tl_phase;
  const V *sv = tl_phstate;
  tl_phase = PH_CONS;
  tl_phstate = s1;
  int r = tl_spec.cons(s1);
  tl_phase = p;
  tl_phstate = sv;
  return r;
}

static inline int acons_ph(V *s0, V *s1) {
  int p = tl_phase;
  const V *sv = tl_phstate;
  tl_phase = PH_ACONS;
  tl_phstate = s1;
  int r = tl_spec.acons(s0, s1);
  tl_phase = p;
  tl_phstate = sv;
  return r;
}

static __thread int emit_aid = -1;

static _Noreturn void unassigned_fail(V *s1) {
  tl_phase = PH_INCOMP; tl_phstate = s1;
  tl_fail(175, "successor state is not completely specified");
}

static inline int has_vnone(const V *s, int n) {
  int i = 0;
#if defined(__AVX512F__) && !defined(TLAC_NO_SIMD)
  if (n >= 16) {
    __m512i vn = _mm512_set1_epi32(-1);
    for (; i + 16 <= n; i += 16) {
      if (_mm512_cmpeq_epi32_mask(_mm512_loadu_si512((const void *)(s + i)), vn)) return 1;
    }
  }
#endif
#if defined(__AVX512VL__) && defined(__AVX512F__) && !defined(TLAC_NO_SIMD)
  if (i + 8 <= n) {
    __m256i vn = _mm256_set1_epi32(-1);
    for (; i + 8 <= n; i += 8) {
      if (_mm256_cmpeq_epi32_mask(_mm256_loadu_si256((const __m256i *)(s + i)), vn)) return 1;
    }
  }
#elif defined(__AVX2__) && !defined(TLAC_NO_SIMD)
  if (i + 8 <= n) {
    __m256i vn = _mm256_set1_epi32(-1);
    for (; i + 8 <= n; i += 8) {
      if (_mm256_movemask_epi8(_mm256_cmpeq_epi32(_mm256_loadu_si256((const __m256i *)(s + i)), vn))) return 1;
    }
  }
#endif
#if defined(__AVX512VL__) && defined(__AVX512F__) && !defined(TLAC_NO_SIMD)
  if (i + 4 <= n) {
    __m128i vn = _mm_set1_epi32(-1);
    for (; i + 4 <= n; i += 4) {
      if (_mm_cmpeq_epi32_mask(_mm_loadu_si128((const __m128i *)(s + i)), vn)) return 1;
    }
  }
#elif defined(__SSE2__) && !defined(TLAC_NO_SIMD)
  if (i + 4 <= n) {
    __m128i vn = _mm_set1_epi32(-1);
    for (; i + 4 <= n; i += 4) {
      if (_mm_movemask_epi8(_mm_cmpeq_epi32(_mm_loadu_si128((const __m128i *)(s + i)), vn))) return 1;
    }
  }
#endif
  for (; i < n; i++) if (s[i] == VNONE) return 1;
  return 0;
}

static void fp_emit(V *s0, V *s1, int chk) {
  TL_ENTER(0);
  tstat_add(&tstat[tid].gen, 1);
  uint64_t sk = cur_succ++;
  if (__builtin_expect(!fp_notrace && sk >= (1ull << 24), 0))
    tl_fail(75 | TL_LOCAL, "TLAC_FP: state has >= 2^24 successors");
  if (chk && __builtin_expect(has_vnone(s1, NS), 0)) { no_trunc = 1; unassigned_fail(s1); }
  if (tl_spec.cons) {
    uint64_t m = TL_MARK();
    no_trunc = 1;
    if (!cons_ph(s1) || !acons_ph(s0, s1)) {
      uint32_t w_c[NW ? NW : 1];
      V rs[2 * NS], *cs = s1;
      int pk_ok = !tl_spec.pack || tl_spec.pack(s1, w_c);
      if (!pk_ok && tl_spec.reunbox) {
        memcpy(rs, s1, 2 * (size_t)NS * sizeof(V));
        if (tl_spec.reunbox(rs) && tl_spec.pack(rs, w_c)) { cs = rs; pk_ok = 1; }
      }
      if (!pk_ok) {
        outside(s1, 0, 1);
      } else {
        int k = PHC(PH_INV, cs, tl_spec.inv(cs));
        if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_INV, k, 0, (int64_t)head_ix, cs);
        else if (tl_spec.nact) {
          k = PHC(PH_ACT, cs, tl_spec.act(s0, cs));
          if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_ACT, k, 0, (int64_t)head_ix, cs);
        }
      }
      no_trunc = 0;
      TL_REL0(m);
      TL_LEAVE();
      return;
    }
    no_trunc = 0;
    TL_REL0(m);
  }
  V psb[NS ? NS : 1], *ps;
  uint32_t w[NW ? NW : 1];
  w[0] = 0;
#ifdef TLAC_STATS
  int use_rflt = 0;
#else
  int use_rflt = rflt_on;
#endif
  int pr = persist_and_pack(s1, psb, &ps, w, 1, use_rflt);
  if (!pr) { outside(s1, 0, 0); TL_LEAVE(); return; }
  if (pr < 0) goto fp_dup;
  uint64_t h0, h1;
  shash128_fp(w, NW, &h0, &h1);
#ifdef TLAC_STATS
  act_stats_record(tl_act_id, w, h0);
#endif
  if (!tl_spec.nsym && use_rflt && rflt_hit(w, h1)) goto fp_dup;
  if (NW == 1) bw[bn] = w[0];
  else if (NW == 2) memcpy(bw + (size_t)bn * 2, w, 8);
  else if (NW == 4) memcpy(bw + (size_t)bn * 4, w, 16);
  else if (NW == 3) { memcpy(bw + (size_t)bn * 3, w, 8); bw[(size_t)bn * 3 + 2] = w[2]; }
  else if (NW) memcpy(bw + (size_t)bn * (size_t)NW, w, (size_t)NW * 4u);
  bpr[bn] = (uint32_t)head_ix;
  bact[bn] = tl_actseq;
  bsucc[bn] = (uint32_t)sk;
  bh[bn] = h0;
  bh1[bn++] = h1;
  if (bn == BK) {
    uint64_t hx = head_ix;
    fp_bflush();
    head_ix = hx;
  }
fp_dup:
  if (tl_spec.nact) {
    uint64_t m = TL_MARK();
    no_trunc = 1;
    int k = PHC(PH_ACT, s1, tl_spec.act(s0, s1));
    no_trunc = 0;
    if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_ACT, k, 0, (int64_t)head_ix, s1);
    TL_REL0(m);
  }
  TL_LEAVE();
}

static inline void tl_emit_impl(V *s0, V *s1, int chk) {
  if (__builtin_expect(ocap, 0)) {
    if (ocap == 6) { fp_emit(s0, s1, chk); return; }
    if (ocap == 1) oemit(s1);
    else if (ocap == 3) replay_emit(s0, s1, chk);
    else if (ocap == 4) ap_emit(s1, chk);
    else if (ocap == 5) fp_replay_emit(s0, s1, chk);
    else disk_emit(s0, s1, chk);
    return;
  }
  TL_ENTER(0);
  tstat_add(&tstat[tid].gen, 1);
  cur_succ++;
  if (chk && __builtin_expect(has_vnone(s1, NS), 0)) { no_trunc = 1; unassigned_fail(s1); }
  if (tl_spec.cons) {
    uint64_t m = TL_MARK();
    no_trunc = 1;
    if (!cons_ph(s1) || !acons_ph(s0, s1)) {
      uint32_t w_c[NW ? NW : 1];
      V rs[2 * NS], *cs = s1;
      int pk_ok = !tl_spec.pack || tl_spec.pack(s1, w_c);
      if (!pk_ok && tl_spec.reunbox) {
        memcpy(rs, s1, 2 * (size_t)NS * sizeof(V));
        if (tl_spec.reunbox(rs) && tl_spec.pack(rs, w_c)) { cs = rs; pk_ok = 1; }
      }
      if (!pk_ok) {
        outside(s1, 0, 1);
      } else {
        int k = PHC(PH_INV, cs, tl_spec.inv(cs));
        if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_INV, k, 0, (int64_t)head_ix, cs);
        else if (tl_spec.nact) {
          k = PHC(PH_ACT, cs, tl_spec.act(s0, cs));
          if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_ACT, k, 0, (int64_t)head_ix, cs);
        }
      }
      no_trunc = 0;
      TL_REL0(m);
      TL_LEAVE();
      return;
    }
    no_trunc = 0;
    TL_REL0(m);
  }
  V psb[NS], *ps;
  uint32_t w[NW];
#if defined(TLAC_STATS) || defined(TLAC_DUMP_DOT) || defined(TLAC_WORK)
  int use_rflt = 0;
#else
  int use_rflt = rflt_on;
#endif
  int pr = persist_and_pack(s1, psb, &ps, w, 1, use_rflt);
  if (!pr) { outside(s1, 0, 0); TL_LEAVE(); return; }
  if (pr < 0) goto dup;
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
      h = shash(w);
      if (!tl_spec.nsym && use_rflt && rflt_hit(w, h)) goto dup;
      if (NW) memcpy(bw + (size_t)bn * NW, w, (size_t)NW * 4);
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
      if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_ACT, k, 0, (int64_t)head_ix, s1);
      TL_REL0(m);
    }
    TL_LEAVE();
    return;
  }
  if (tl_spec.view) {
    uint64_t vm = TL_MARK();
    V vw = tl_persist(v_norm(PHC(PH_VIEW, ps, tl_spec.view(ps))));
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
    if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_INV, k, 0, (int64_t)head_ix, ps);
    else if (NMAX) max_eval(ps, idx);
  } else if (isnew && NMAX) {
    max_eval(ps, idx);
  }
  if (tl_spec.nact) {
    int k = PHC(PH_ACT, s1, tl_spec.act(s0, s1));
    if (__builtin_expect(k >= 0, 0)) lvl_viol_record_slots(LV_ACT, k, 0, (int64_t)head_ix, s1);
  }
#ifdef TLAC_WORK
  work_record_edge((uint32_t)head_ix, (uint32_t)idx, s0, s1, tl_act_id);
#endif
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

static inline void sset_w(uint64_t v, int w, uint64_t m) {
  if (m) atomic_fetch_or_explicit((_Atomic uint64_t *)&sbits[v * (uint64_t)SW + (uint64_t)w], m, memory_order_relaxed);
}

#define LEV(e) ({ uint64_t m_ = TL_MARK(); int r_ = (e); TL_REL0(m_); r_; })

static void live_init(uint64_t ix, V *s) {
  const tl_glive *G = tl_spec.glive;
  if (G->nci) {
    uint64_t loc[SW];
    memset(loc, 0, sizeof loc);
    for (int c = 0; c < G->nci; c++) if (LEV(G->sp[c](s))) loc[c >> 6] |= 1ull << (c & 63);
    for (int w = 0; w < SW; w++) sset_w(ix, w, loc[w]);
  }
  if (G->nc > G->nci) atomic_fetch_or_explicit(&ipend[ix >> 6], 1ull << (ix & 63), memory_order_relaxed);
}

static inline int claim(uint64_t j) {
  if (j >= ninit) return 0;
  uint64_t b = 1ull << (j & 63);
  return (atomic_fetch_and_explicit(&ipend[j >> 6], ~b, memory_order_relaxed) & b) != 0;
}

static void live_after(uint64_t i, V *s0) {
  const tl_glive *G = tl_spec.glive;
  const uint32_t *rec = elogs[tid].p + cur_rec;
  uint32_t n = rec[0];
  V sv[2 * NS];
  tl_phase = PH_LIVE;
  if (G->nc > G->nci) {
    if (claim(i)) npush(i);
    for (uint32_t x = 0; x < n; x++) if (claim(rec[1 + (uint64_t)x * ES])) npush(rec[1 + (uint64_t)x * ES]);
  }
  uint64_t loc[SW];
  if (nsn && G->nc) for (uint64_t k = 0; k < nsn; k++) {
    uint32_t j = nsuc[k];
    unpack(states + (uint64_t)j * NW, sv);
    memset(loc, 0, sizeof loc);
    for (int c = j < ninit ? G->nci : 0; c < G->nc; c++) if (LEV(G->sp[c](sv))) loc[c >> 6] |= 1ull << (c & 63);
    for (int w = 0; w < SW; w++) sset_w(j, w, loc[w]);
  }
  nsn = 0;
  memset(loc, 0, sizeof loc);
  for (int c = G->nc; c < GSP; c++) if (LEV(G->sp[c](s0))) loc[c >> 6] |= 1ull << (c & 63);
  if (G->nstut) for (int a = 0; a < GAP; a++) if (G->ap_kind[a] == 0 && LEV(G->ap[a](s0, s0))) {
    int b = GSP + G->ap_stut[a]; loc[b >> 6] |= 1ull << (b & 63);
  }
  for (int w = 0; w < SW; w++) sset_w(i, w, loc[w]);
  if (GAP && n) {
    const _Atomic uint64_t *sb = (const _Atomic uint64_t *)(sbits + i * (uint64_t)SW);
    int act[GAP], nact = 0;
    for (int a = 0; a < GAP; a++) {
      unsigned char k = G->ap_kind[a];
      if (!k || ((atomic_load_explicit(&sb[G->ap_en[a] >> 6], memory_order_relaxed) >> (G->ap_en[a] & 63)) & 1u)) act[nact++] = a;
    }
    if (nact) for (uint32_t x = 0; x < n; x++) {
      uint32_t *e = (uint32_t *)rec + 1 + (uint64_t)x * ES;
      unpack(states + (uint64_t)e[0] * NW, sv);
      for (int k = 0; k < nact; k++) { int a = act[k]; if (LEV(G->ap[a](s0, sv))) e[1 + (a >> 5)] |= 1u << (a & 31); }
    }
  }
  tl_phase = PH_NONE;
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
#elif defined(TLAC_DUMP_DOT) || defined(TLAC_WORK)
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
    if (ocap == 2 && !dimm) { if (!dprobe) lvl_viol_record_slots(LV_DEAD, 0, 0, (int64_t)i, cur); return; }
    if (DISK && dimm) {
      tl_err_lock();
      printf("Error: Deadlock reached.\n");
      printf("Error: The behavior up to this point is:\n");
      print_trace((int64_t)i, NULL);
      if (ofp && !odone) { fputc('D', ofp); opacked(st); fputc('\n', ofp); }
      finish(11);
    }
    lvl_viol_record_slots(LV_DEAD, 0, 0, (int64_t)i, cur);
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
  if (so_armed) siglongjmp(so_jb, 1);
  _exit(75);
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
  tl_flush_hook = on_fail;
#ifdef TLAC_DUMP_DOT
  dot_thread_open();
#endif
  in_search = 1;
  if (sigsetjmp(so_jb, 1)) { so_armed = 0; tl_fail_so(); }
  so_armed = 1;
  if (BATCH) {
    bw = malloc((size_t)BK * (size_t)(NW ? NW : 1) * 4);
    bpr = malloc(BK * 4);
    bact = malloc(BK * 4);
    bh = malloc(BK * 8);
    if (!bw || !bpr || !bact || !bh) { perror("malloc"); exit(75); }
#ifdef TLAC_NOFAST
    if (0) {
#else
    if (tl_spec.nsym || ALL_TYPED || NW > 4) {
#endif
      if (NW == 1) { rflt1 = malloc(RFLT_N * 4); if (!rflt1) { perror("malloc"); exit(75); } rflt_on = 1; }
      else if (NW == 2) { rflt2 = malloc(RFLT_N * 8); if (!rflt2) { perror("malloc"); exit(75); } rflt_on = 1; }
      else if (NW >= 1 && NW <= 4) { rflt4 = malloc(RFLT4_N * 16); if (!rflt4) { perror("malloc"); exit(75); } rflt_on = 1; }
      else if (NW > 4) {
        uint32_t wn = NW > 32 ? RFLT_W_S : RFLT_W_N;
        rflt_wh = malloc((size_t)wn * sizeof(uint64_t));
        rflt_ww = malloc((size_t)wn * (size_t)NW * sizeof(uint32_t));
        if (!rflt_wh || !rflt_ww) { perror("malloc"); exit(75); }
        rflt_wm = wn - 1u;
        rflt_on = 1;
      }
    }
  }
  for (;;) {
    uint64_t ch = lvl_chunk;
    for (;;) {
      if (__builtin_expect(term || atomic_load_explicit(&early_stop, memory_order_relaxed), 0)) {
        if (term) atomic_store_explicit(&early_stop, STOP_TERM, memory_order_relaxed);
        break;
      }
      uint64_t c = atomic_fetch_add_explicit(&next_ix, ch, memory_order_relaxed);
      if (c >= lvl_hi) break;
      tl_qs();
      if (atomic_load_explicit(&halt, memory_order_relaxed)) { tl_offline(); for (;;) pause(); }
      uint64_t e = c + ch < lvl_hi ? c + ch : lvl_hi;
      for (uint64_t i = c; i < e; i++) {
        if (parent[i] != HOLE) expand(i, states + i * NW);
        if (__builtin_expect(has_limits, 0)) {
          if (term) { atomic_store_explicit(&early_stop, STOP_TERM, memory_order_relaxed); break; }
          if (atomic_load_explicit(&early_stop, memory_order_relaxed)) break;
          if (max_states && atomic_load_explicit(&nalloc, memory_order_relaxed) >= max_states && distinct() >= max_states) {
            atomic_store_explicit(&early_stop, STOP_STATES, memory_order_relaxed);
            break;
          }
          if (timeout_sec > 0.0 && (i & 63u) == 0 && elapsed() >= timeout_sec) {
            atomic_store_explicit(&early_stop, STOP_TIMEOUT, memory_order_relaxed);
            break;
          }
        }
      }
      if (tid == 0) {
        if (term) { atomic_store_explicit(&early_stop, STOP_TERM, memory_order_relaxed); break; }
        double t = elapsed();
        if (timeout_sec > 0.0 && t >= timeout_sec) {
          atomic_store_explicit(&early_stop, STOP_TIMEOUT, memory_order_relaxed);
          break;
        }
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
        if (lvl_viol.kind) lvl_viol_report();
        int es = atomic_load_explicit(&early_stop, memory_order_relaxed);
        if (!es && term) {
          es = STOP_TERM;
          atomic_store_explicit(&early_stop, STOP_TERM, memory_order_relaxed);
        }
        if (es) {
          done = 1;
        } else {
          lvl_depth++;
          lvl_lo = lvl_hi;
          lvl_hi = atomic_load(&nalloc);
          lvl_chunk = calc_chunk(lvl_hi - lvl_lo);
          atomic_store(&next_ix, lvl_lo);
          if (lvl_lo == lvl_hi) {
            done = 1;
          } else if (max_states && distinct() >= max_states) {
            atomic_store_explicit(&early_stop, STOP_STATES, memory_order_relaxed);
            done = 1;
          } else if (max_depth && lvl_depth >= max_depth) {
            atomic_store_explicit(&early_stop, STOP_DEPTH, memory_order_relaxed);
            done = 1;
          } else if (timeout_sec > 0.0 && elapsed() >= timeout_sec) {
            atomic_store_explicit(&early_stop, STOP_TIMEOUT, memory_order_relaxed);
            done = 1;
          }
        }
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

static void *fp_worker(void *arg) {
  tid = (int)(intptr_t)arg;
  if (tid) stack_guard();
  tl_thread_init();
  tl_flush_hook = on_fail;
  in_search = 1;
  ocap = 6;
  if (sigsetjmp(so_jb, 1)) { so_armed = 0; tl_fail_so(); }
  so_armed = 1;
  bw = malloc((size_t)BK * (size_t)(NW ? NW : 1) * 4u);
  bpr = malloc(BK * 4u);
  bact = malloc(BK * 4u);
  bsucc = malloc(BK * 4u);
  bh = malloc(BK * 8u);
  bh1 = malloc(BK * 8u);
  if (!bw || !bpr || !bact || !bsucc || !bh || !bh1) { perror("malloc"); exit(75); }
#ifdef TLAC_NOFAST
  if (0) {
#else
  if (tl_spec.nsym || ALL_TYPED || NW > 4) {
#endif
    if (NW == 1) { rflt1 = malloc(RFLT_N * 4u); if (!rflt1) { perror("malloc"); exit(75); } rflt_on = 1; }
    else if (NW == 2) { rflt2 = malloc(RFLT_N * 8u); if (!rflt2) { perror("malloc"); exit(75); } rflt_on = 1; }
    else if (NW >= 1 && NW <= 4) { rflt4 = malloc(RFLT4_N * 16u); if (!rflt4) { perror("malloc"); exit(75); } rflt_on = 1; }
    else if (NW > 4) {
      uint32_t wn = NW > 32 ? RFLT_W_S : RFLT_W_N;
      rflt_wh = malloc((size_t)wn * sizeof(uint64_t));
      rflt_ww = malloc((size_t)wn * (size_t)NW * sizeof(uint32_t));
      if (!rflt_wh || !rflt_ww) { perror("malloc"); exit(75); }
      rflt_wm = wn - 1u;
      rflt_on = 1;
    }
  }
  for (;;) {
    uint64_t ch = lvl_chunk;
    const uint32_t *cur = fp_buf[fp_cur];
    const uint64_t *cvalid = fp_valid_buf[fp_cur];
    for (;;) {
      if (__builtin_expect(term || atomic_load_explicit(&early_stop, memory_order_relaxed), 0)) {
        if (term) atomic_store_explicit(&early_stop, STOP_TERM, memory_order_relaxed);
        break;
      }
      uint64_t c = atomic_fetch_add_explicit(&next_ix, ch, memory_order_relaxed);
      if (c >= lvl_hi) break;
      tl_qs();
      if (atomic_load_explicit(&halt, memory_order_relaxed)) { tl_offline(); for (;;) pause(); }
      uint64_t e = c + ch < lvl_hi ? c + ch : lvl_hi;
      for (uint64_t i = c; i < e; i++) {
        if ((cvalid[i >> 6] >> (i & 63u)) & 1u) expand(i, cur + i * (uint64_t)NW);
        if (__builtin_expect(has_limits, 0)) {
          if (term) { atomic_store_explicit(&early_stop, STOP_TERM, memory_order_relaxed); break; }
          if (atomic_load_explicit(&early_stop, memory_order_relaxed)) break;
          if (max_states && fp_prev_distinct + atomic_load_explicit(&nalloc, memory_order_relaxed) >= max_states && distinct() >= max_states) {
            atomic_store_explicit(&early_stop, STOP_STATES, memory_order_relaxed);
            break;
          }
          if (timeout_sec > 0.0 && (i & 63u) == 0 && elapsed() >= timeout_sec) {
            atomic_store_explicit(&early_stop, STOP_TIMEOUT, memory_order_relaxed);
            break;
          }
        }
      }
      if (tid == 0) {
        if (term) { atomic_store_explicit(&early_stop, STOP_TERM, memory_order_relaxed); break; }
        double t = elapsed();
        if (timeout_sec > 0.0 && t >= timeout_sec) {
          atomic_store_explicit(&early_stop, STOP_TIMEOUT, memory_order_relaxed);
          break;
        }
        if (t - last_progress >= 60) {
          last_progress = t;
          printf("Progress: ");
          stats_line();
          fflush(stdout);
        }
      }
    }
    {
      if (bn) { tl_transient_begin(); fp_bflush(); }
      fp_close_chunk();
      tl_offline();
      int r = pthread_barrier_wait(&bar);
      if (r == PTHREAD_BARRIER_SERIAL_THREAD) {
        if (lvl_viol.kind) lvl_viol_report();
        int es = atomic_load_explicit(&early_stop, memory_order_relaxed);
        if (!es && term) {
          es = STOP_TERM;
          atomic_store_explicit(&early_stop, STOP_TERM, memory_order_relaxed);
        }
        if (es) {
          done = 1;
        } else {
          uint64_t nxt_alloc = atomic_load_explicit(&nalloc, memory_order_relaxed);
          if (nxt_alloc > 0 && !fp_notrace) {
            fp_tr_flush_level(lvl_depth + 1, nxt_alloc);
          }
          if (NW) fp_reclaim(fp_buf[fp_cur], fp_cur_alloc * (uint64_t)NW * 4u);
          fp_reclaim(fp_valid_buf[fp_cur], ((fp_cur_alloc + 63u) >> 6) * sizeof(uint64_t));
          fp_cur ^= 1;
          fp_cur_alloc = nxt_alloc;
          fp_prev_distinct = distinct();
          lvl_depth++;
          lvl_lo = 0;
          lvl_hi = nxt_alloc;
          lvl_chunk = calc_chunk(lvl_hi);
          atomic_store_explicit(&nalloc, 0, memory_order_relaxed);
          atomic_store_explicit(&next_ix, 0, memory_order_relaxed);
          if (lvl_hi == 0) {
            done = 1;
          } else if (max_states && fp_prev_distinct >= max_states) {
            atomic_store_explicit(&early_stop, STOP_STATES, memory_order_relaxed);
            done = 1;
          } else if (max_depth && lvl_depth >= max_depth) {
            atomic_store_explicit(&early_stop, STOP_DEPTH, memory_order_relaxed);
            done = 1;
          } else if (timeout_sec > 0.0 && elapsed() >= timeout_sec) {
            atomic_store_explicit(&early_stop, STOP_TIMEOUT, memory_order_relaxed);
            done = 1;
          }
        }
      }
      pthread_barrier_wait(&bar);
      if (done) break;
    }
  }
  ocap = 0;
  return NULL;
}


static void on_term(int sig) { (void)sig; if (bfsdone || analyzing) _exit(143); term = 1; }

typedef struct { uint32_t v, low; uint64_t pos; } gframe_t;
typedef struct { uint32_t s, n, tg; } gseg_t;
typedef struct { uint32_t *p; uint64_t n, cap; } u32v_t;

static inline void u32v_push(u32v_t *q, uint32_t x) {
  if (q->n == q->cap) {
    q->cap = q->cap ? q->cap * 2 : 1024;
    q->p = realloc(q->p, q->cap * 4);
    if (!q->p) { perror("realloc"); exit(75); }
  }
  q->p[q->n++] = x;
}

static inline int gabit(uint32_t s, const uint32_t *ed, int a) {
  const tl_glive *G = tl_spec.glive;
  unsigned char k = G->ap_kind[a];
  if (k == 1) return !sbit(s, G->ap_en[a]) || (ed ? (int)((ed[1 + (a >> 5)] >> (a & 31)) & 1u) : 0);
  return ed ? (int)((ed[1 + (a >> 5)] >> (a & 31)) & 1u) : sbit(s, GSP + G->ap_stut[a]);
}

static inline int eaa_ok(uint32_t s, const uint32_t *ed, const int *eaa) {
  for (int i = 0; i < eaa[0]; i++) if (!gabit(s, ed, eaa[1 + i])) return 0;
  return 1;
}

static inline int eas_ok(uint32_t s, const uint64_t *m) {
  const uint64_t *sb = sbits + (uint64_t)s * (uint64_t)SW;
  for (int w = 0; w < SW; w++) if ((sb[w] & m[w]) != m[w]) return 0;
  return 1;
}

typedef struct {
  uint64_t N;
  int tab, nt, ni, np, K;
  const int *cons, *ful, *tmap, *tloc;
  const int *const *nx;
  const int *const *acc_nx;
  const uint8_t *t_self;
  const uint32_t *id, *gst, *gtn, *gcomp;
  const int *aes, *aea, *eaa, *sf;
  uint32_t nn;
} gctx_t;

static inline uint32_t gc_s(const gctx_t *C, uint32_t v) { return C->K == 1 ? v : C->gst[v]; }
static inline int gc_lt(const gctx_t *C, uint32_t v) { return C->K == 1 ? 0 : (int)C->gtn[v]; }
static inline int gc_t(const gctx_t *C, uint32_t v) { return C->K == 1 ? C->tmap[0] : C->tmap[C->gtn[v]]; }
static inline uint32_t gc_id(const gctx_t *C, uint32_t s, int lt) { return C->K == 1 ? s : C->id[(uint64_t)s * (uint64_t)C->K + (uint64_t)lt]; }
static inline int gc_deg(const gctx_t *C, int lt) { return C->K == 1 ? 1 : C->acc_nx[lt][0]; }
static inline int gc_nx(const gctx_t *C, int lt, int ki) { return C->K == 1 ? 0 : C->acc_nx[lt][1 + ki]; }
static inline int gc_self(const gctx_t *C, int lt) { return C->K == 1 ? 1 : C->t_self[lt]; }

static uint32_t gnode_mask(const gctx_t *C, uint32_t v, int np_eff) {
  uint32_t m = 0, s = gc_s(C, v);
  int b = 0;
  for (int i = 0; i < C->aes[0]; i++, b++) if (sbit(s, C->aes[1 + i])) m |= 1u << b;
  if (np_eff) {
    int t = gc_t(C, v);
    for (int p = 0; p < np_eff; p++, b++) if (C->ful[(uint64_t)t * (uint64_t)C->np + (uint64_t)p]) m |= 1u << b;
  }
  return m;
}

static uint32_t gedge_mask(const gctx_t *C, uint32_t s, const uint32_t *ed, int base) {
  uint32_t m = 0;
  for (int i = 0; i < C->aea[0]; i++) if (gabit(s, ed, C->aea[1 + i])) m |= 1u << (base + i);
  return m;
}

static uint64_t gcycle(const gctx_t *C, uint32_t ev, uint32_t cid, const uint32_t *scc, uint32_t kn, const uint32_t *cidx, uint32_t **out_cyc) {
  int np_eff = C->K > 1 ? C->np : 0, base = C->aes[0] + np_eff, R = base + C->aea[0];
  if (R > 20 || ((uint64_t)kn << R) > (1u << 22)) return 0;
  uint32_t M = 1u << R, full = M - 1u, m0 = gnode_mask(C, ev, np_eff);
  if (gc_self(C, gc_lt(C, ev)) && (!C->eaa[0] || eaa_ok(gc_s(C, ev), NULL, C->eaa)) && (m0 | gedge_mask(C, gc_s(C, ev), NULL, base)) == full) {
    uint32_t *cyc = malloc(4); cyc[0] = ev; *out_cyc = cyc; return 1;
  }
  uint64_t S = (uint64_t)kn * (uint64_t)M;
  uint32_t *par = malloc(S * 4), *dist = malloc(S * 4), s0 = cidx[ev] * M + m0, goal_prev = NONE, goal_d = NONE, d = 0;
  memset(par, 0xFF, S * 4); memset(dist, 0xFF, S * 4);
  u32v_t q0 = {0}, q1 = {0};
  par[s0] = s0; dist[s0] = 0; u32v_push(&q0, s0);
  while (q0.n) {
    for (uint64_t h = 0; h < q0.n; h++) {
      uint32_t c = q0.p[h];
      if (dist[c] != d) continue;
      uint32_t v = scc[c / M], m = c % M, s = gc_s(C, v);
      int lt = gc_lt(C, v), deg = gc_deg(C, lt);
      const uint32_t *rec = adj(s);
      int64_t lim = goal_d != NONE ? 0 : (int64_t)rec[0];
      for (int64_t x = -1; x < lim; x++) {
        const uint32_t *ed = x < 0 ? NULL : rec + 1 + (uint64_t)x * ES;
        if (C->eaa[0] && !eaa_ok(s, ed, C->eaa)) continue;
        uint32_t s1 = x < 0 ? s : ed[0], em = gedge_mask(C, s, ed, base), nd = d + (uint32_t)(x >= 0);
        for (int ki = 0; ki < deg; ki++) {
          uint32_t w = gc_id(C, s1, gc_nx(C, lt, ki));
          if (w == NONE || C->gcomp[w] != cid) continue;
          uint32_t m2 = m | em | gnode_mask(C, w, np_eff);
          if (w == ev && m2 == full) { goal_prev = c; goal_d = nd; if (x < 0) goto done_bfs; break; }
          uint32_t nc_ = cidx[w] * M + m2;
          if (dist[nc_] > nd) { dist[nc_] = nd; par[nc_] = c; u32v_push(x < 0 ? &q0 : &q1, nc_); }
        }
      }
    }
    if (goal_d != NONE) break;
    u32v_t tmp = q0; q0 = q1; q1 = tmp; q1.n = 0; d++;
  }
done_bfs:;
  uint64_t nc = 0;
  if (goal_prev != NONE) {
    for (uint32_t c = goal_prev; c != s0; c = par[c]) nc++;
    nc += 2;
    uint32_t *cyc = malloc(nc * 4);
    uint64_t p = nc - 1;
    cyc[p] = ev;
    for (uint32_t c = goal_prev; c != s0; c = par[c]) cyc[--p] = scc[c / M];
    cyc[0] = ev; *out_cyc = cyc;
  }
  free(q0.p); free(q1.p); free(par); free(dist);
  return nc;
}

static uint32_t gpath_greedy(const gctx_t *C, uint32_t from, int kind, int idx_, uint32_t cid, uint32_t *mark, uint32_t *mstamp, uint32_t *bpar, uint32_t *bq, u32v_t *cyc) {
  uint32_t st = ++(*mstamp);
  uint64_t h = 0, t = 0;
  bq[t++] = from; mark[from] = st;
  while (h < t) {
    uint32_t v = bq[h++], s = gc_s(C, v), step = NONE;
    int lt = gc_lt(C, v), deg = gc_deg(C, lt), hit = 0;
    const uint32_t *rec = adj(s);
    if (kind == 0) hit = sbit(s, idx_);
    else if (kind == 1) hit = C->ful[(uint64_t)gc_t(C, v) * (uint64_t)C->np + (uint64_t)idx_];
    else if (kind == 2) hit = v == (uint32_t)idx_;
    else for (int64_t x = -1; x < (int64_t)rec[0] && !hit; x++) {
      const uint32_t *ed = x < 0 ? NULL : rec + 1 + (uint64_t)x * ES;
      if ((C->eaa[0] && !eaa_ok(s, ed, C->eaa)) || (kind == 3 && !gabit(s, ed, idx_))) continue;
      for (int ki = 0; ki < deg && !hit; ki++) {
        uint32_t w = gc_id(C, x < 0 ? s : ed[0], gc_nx(C, lt, ki));
        if (w != NONE && C->gcomp[w] == cid) {
          hit = 1;
          step = w;
        }
      }
    }
    if (hit) {
      uint64_t k = 0;
      for (uint32_t x = v; x != from; x = bpar[x]) k++;
      uint64_t j = cyc->n + k;
      for (uint64_t i = 0; i < k; i++) u32v_push(cyc, 0);
      for (uint32_t x = v; x != from; x = bpar[x]) cyc->p[--j] = x;
      if (step != NONE) { u32v_push(cyc, step); return step; }
      return v;
    }
    for (int64_t x = -1; x < (int64_t)rec[0]; x++) {
      const uint32_t *ed = x < 0 ? NULL : rec + 1 + (uint64_t)x * ES;
      if (C->eaa[0] && !eaa_ok(s, ed, C->eaa)) continue;
      for (int ki = 0; ki < deg; ki++) {
        uint32_t w = gc_id(C, x < 0 ? s : ed[0], gc_nx(C, lt, ki));
        if (w != NONE && C->gcomp[w] == cid && mark[w] != st) { mark[w] = st; bpar[w] = v; bq[t++] = w; }
      }
    }
  }
  tl_fail(75 | TL_LOCAL, "liveness: no path inside a strongly connected component");
}

static uint64_t gcycle_greedy(const gctx_t *C, uint32_t ev, uint32_t cid, uint32_t **out_cyc) {
  uint32_t *mark = calloc((size_t)C->nn + 1, 4), *bpar = malloc(((size_t)C->nn + 1) * 4), *bq = malloc(((size_t)C->nn + 1) * 4), mstamp = 0, cur = ev;
  u32v_t cyc = {0};
  u32v_push(&cyc, ev);
  for (int i = 0; i < C->aes[0]; i++) {
    int ok = 0;
    for (uint64_t k = 0; k < cyc.n && !ok; k++) ok = sbit(gc_s(C, cyc.p[k]), C->aes[1 + i]);
    if (!ok) cur = gpath_greedy(C, cur, 0, C->aes[1 + i], cid, mark, &mstamp, bpar, bq, &cyc);
  }
  if (C->K > 1) for (int p = 0; p < C->np; p++) {
    int ok = 0;
    for (uint64_t k = 0; k < cyc.n && !ok; k++) ok = C->ful[(uint64_t)gc_t(C, cyc.p[k]) * (uint64_t)C->np + (uint64_t)p];
    if (!ok) cur = gpath_greedy(C, cur, 1, p, cid, mark, &mstamp, bpar, bq, &cyc);
  }
  for (int i = 0; i < C->aea[0]; i++) {
    int a = C->aea[1 + i], ok = 0;
    for (uint64_t k = 0; k + 1 < cyc.n && !ok; k++) {
      uint32_t s0 = gc_s(C, cyc.p[k]), s1 = gc_s(C, cyc.p[k + 1]);
      if (s0 == s1) ok = (!C->eaa[0] || eaa_ok(s0, NULL, C->eaa)) && gabit(s0, NULL, a);
      else {
        for (uint32_t x = 0, n = adj(s0)[0]; x < n && !ok; x++) {
          const uint32_t *ed = adj(s0) + 1 + (uint64_t)x * ES;
          ok = ed[0] == s1 && (!C->eaa[0] || eaa_ok(s0, ed, C->eaa)) && gabit(s0, ed, a);
        }
      }
    }
    if (!ok) cur = gpath_greedy(C, cur, 3, a, cid, mark, &mstamp, bpar, bq, &cyc);
  }
  if (cur == ev && cyc.n == 1) cur = gpath_greedy(C, cur, 4, 0, cid, mark, &mstamp, bpar, bq, &cyc);
  if (cur != ev) gpath_greedy(C, cur, 2, (int)ev, cid, mark, &mstamp, bpar, bq, &cyc);
  free(mark); free(bpar); free(bq);
  *out_cyc = cyc.p;
  return cyc.n;
}

static uint64_t cyc_print_len(const gctx_t *C, uint32_t ev, const uint32_t *cyc, uint64_t nc) {
  uint32_t es = gc_s(C, ev), last = es;
  uint64_t ce = nc ? nc - 1 : 0, cnt = 0;
  while (ce > 1 && gc_s(C, cyc[ce - 1]) == es) ce--;
  for (uint64_t i = 1; i < ce; i++) { uint32_t s = gc_s(C, cyc[i]); if (s != last) { last = s; cnt++; } }
  return cnt;
}

static _Noreturn void glasso_emit(const gctx_t *C, const uint8_t *acc_bits) {
  u32v_t ents = {0};
  uint32_t *ppar = NULL;
  if (!C->tab) {
    uint32_t *dep = malloc(C->N * 4), dmin = NONE;
    for (uint64_t s = 0; s < C->N; s++) {
      dep[s] = parent[s] == NONE ? 0 : parent[s] == HOLE ? NONE : dep[parent[s]] + 1;
      uint32_t c = C->gcomp[s];
      if (c != NONE && (acc_bits[c >> 3] >> (c & 7) & 1u) && dep[s] < dmin) dmin = dep[s];
    }
    for (uint64_t s = 0; s < C->N; s++) {
      uint32_t c = C->gcomp[s];
      if (c != NONE && (acc_bits[c >> 3] >> (c & 7) & 1u) && dep[s] == dmin) u32v_push(&ents, (uint32_t)s);
    }
    free(dep);
  } else {
    uint64_t M = C->N * (uint64_t)C->nt;
    if (M >= NONE) tl_fail(75 | TL_LOCAL, "liveness: behaviour graph too large");
    uint32_t *dist = malloc(M * 4), d = 0;
    ppar = malloc(M * 4);
    memset(dist, 0xFF, M * 4); memset(ppar, 0xFF, M * 4);
    u32v_t q0 = {0}, q1 = {0};
    for (uint64_t s = 0; s < ninit; s++) for (int t = 0; t < C->ni; t++) if (C->cons[t] < 0 || sbit(s, C->cons[t])) {
      uint32_t u = (uint32_t)(s * (uint64_t)C->nt + (uint64_t)t);
      dist[u] = 0; ppar[u] = NONE; u32v_push(&q0, u);
    }
    while (q0.n) {
      for (uint64_t h = 0; h < q0.n; h++) {
        uint32_t u = q0.p[h];
        if (dist[u] != d) continue;
        uint32_t s = u / (uint32_t)C->nt;
        int t = (int)(u % (uint32_t)C->nt), lt = C->tloc[t];
        if (lt >= 0) {
          uint32_t v = gc_id(C, s, lt);
          if (v != NONE && C->gcomp[v] != NONE && (acc_bits[C->gcomp[v] >> 3] >> (C->gcomp[v] & 7) & 1u)) u32v_push(&ents, u);
        }
        const int *ntx = C->nx[t];
        const uint32_t *rec = adj(s);
        int64_t lim = ents.n ? 0 : (int64_t)rec[0];
        for (int64_t x = -1; x < lim; x++) {
          uint32_t s1 = x < 0 ? s : rec[1 + (uint64_t)x * ES], nd = d + (uint32_t)(x >= 0);
          for (int k = 0; k < ntx[0]; k++) {
            int t1 = ntx[1 + k];
            if (C->cons[t1] >= 0 && !sbit(s1, C->cons[t1])) continue;
            uint32_t w = s1 * (uint32_t)C->nt + (uint32_t)t1;
            if (dist[w] > nd) { dist[w] = nd; ppar[w] = u; u32v_push(x < 0 ? &q0 : &q1, w); }
          }
        }
      }
      if (ents.n) break;
      u32v_t tmp = q0; q0 = q1; q1 = tmp; q1.n = 0; d++;
    }
    free(q0.p); free(q1.p); free(dist);
  }
  uint32_t *scc = malloc(((size_t)C->nn + 1) * 4), *cidx = malloc(((size_t)C->nn + 1) * 4);
  int *eff_aea = C->sf && C->sf[0] > 0 ? malloc(((size_t)C->aea[0] + (size_t)C->sf[0] + 1) * sizeof(int)) : NULL;
  gctx_t C2 = *C;
  uint32_t best_u = ents.p[0], best_ev = 0, last_cid = NONE, *best_cyc = NULL;
  uint64_t best_nc = 0, best_len = UINT64_MAX, kn = 0, lim = ents.n < 32 ? ents.n : 32;
  for (uint64_t ei = 0; ei < lim; ei++) {
    uint32_t u = ents.p[ei], ev = !C->tab ? u : gc_id(C, u / (uint32_t)C->nt, C->tloc[u % (uint32_t)C->nt]), cid = C->gcomp[ev];
    if (cid != last_cid) {
      kn = 0;
      for (uint32_t v = 0; v < C->nn; v++) if (C->gcomp[v] == cid) { cidx[v] = (uint32_t)kn; scc[kn++] = v; }
      last_cid = cid;
      if (eff_aea) {
        uint64_t all_e[SW ? SW : 1];
        memset(all_e, 0xFF, sizeof all_e);
        for (uint64_t k = 0; k < kn; k++) {
          const uint64_t *sb = sbits + (uint64_t)gc_s(C, scc[k]) * (uint64_t)SW;
          for (int sw = 0; sw < SW; sw++) all_e[sw] &= sb[sw];
        }
        int na = C->aea[0];
        for (int i = 0; i < na; i++) eff_aea[1 + i] = C->aea[1 + i];
        for (int f = 0; f < C->sf[0]; f++) {
          int e = C->sf[1 + 2 * f], a = C->sf[2 + 2 * f];
          if ((all_e[e >> 6] >> (e & 63)) & 1u) continue;
          int dup = 0;
          for (int i = 0; i < na && !dup; i++) dup = eff_aea[1 + i] == a;
          if (!dup) eff_aea[1 + na++] = a;
        }
        eff_aea[0] = na;
        C2.aea = eff_aea;
      }
    }
    uint32_t *cyc = NULL;
    uint64_t nc = gcycle(&C2, ev, cid, scc, (uint32_t)kn, cidx, &cyc);
    if (!nc) {
      if (best_cyc) continue;
      nc = gcycle_greedy(&C2, ev, cid, &cyc);
      best_u = u;
      best_ev = ev;
      best_cyc = cyc;
      best_nc = nc;
      break;
    }
    uint64_t pl = cyc_print_len(&C2, ev, cyc, nc);
    if (pl < best_len) {
      free(best_cyc);
      best_u = u;
      best_ev = ev;
      best_cyc = cyc;
      best_nc = nc;
      best_len = pl;
      if (pl == 0) break;
    } else {
      free(cyc);
    }
  }
  uint64_t npre = 0;
  for (uint32_t x = best_u; x != NONE; x = C->tab ? ppar[x] : parent[x]) npre++;
  uint32_t *pre = malloc(npre * 4);
  uint64_t j = npre;
  for (uint32_t x = best_u; x != NONE; x = C->tab ? ppar[x] : parent[x]) pre[--j] = C->tab ? x / (uint32_t)C->nt : x;
  tl_err_lock();
  printf("Error: Temporal properties were violated.\n\nError: The following behavior constitutes a counter-example:\n\n");
  int n = 1;
  uint32_t last = NONE, es = gc_s(C, best_ev);
  for (uint64_t i = 0; i < npre; i++) {
    if (pre[i] != last) {
      last = pre[i];
      print_packed(n, states + (uint64_t)last * NW, n == 1);
      n++;
    }
  }
  int np0 = n - 1;
  uint64_t ce = best_nc ? best_nc - 1 : 0;
  while (ce > 1 && gc_s(C, best_cyc[ce - 1]) == es) ce--;
  for (uint64_t i = 1; i < ce; i++) {
    uint32_t s = gc_s(C, best_cyc[i]);
    if (s != last) {
      last = s;
      print_packed(n, states + (uint64_t)last * NW, 0);
      n++;
    }
  }
  if (n == np0 + 1) printf("State %d: Stuttering\n\n", n);
  else printf("Back to state %d\n\n", np0);
  finish(13);
}

static int gscc_ok(const gctx_t *C, uint32_t cid, const uint32_t *cm, uint32_t kn,
                   const uint64_t *aes_m, const uint64_t *wf_en_m, const uint32_t *req_a, int all_wf) {
  const tl_glive *G = tl_spec.glive;
  int has_aes = C->aes[0] > 0, has_aea = C->aea[0] > 0, has_eaa = C->eaa[0] > 0, EW = ES - 1;
  if (kn == 1) {
    uint32_t v = cm[0], s = gc_s(C, v);
    if (!gc_self(C, gc_lt(C, v)) || (has_eaa && !eaa_ok(s, NULL, C->eaa))) return 0;
    if (C->K > 1) for (int p = 0; p < C->np; p++) if (!C->ful[(uint64_t)gc_t(C, v) * (uint64_t)C->np + (uint64_t)p]) return 0;
    if (has_aes && !eas_ok(s, aes_m)) return 0;
    if (has_aea) {
      if (all_wf) {
        const uint64_t *sb = sbits + (uint64_t)s * (uint64_t)SW;
        for (int sw = 0; sw < SW; sw++) if (sb[sw] & wf_en_m[sw]) return 0;
      } else for (int i = 0; i < C->aea[0]; i++) if (!gabit(s, NULL, C->aea[1 + i])) return 0;
    }
    return 1;
  }
  if (C->K > 1) for (int p = 0; p < C->np; p++) {
    int f = 0;
    for (uint32_t k = 0; k < kn && !f; k++) f = C->ful[(uint64_t)gc_t(C, cm[k]) * (uint64_t)C->np + (uint64_t)p];
    if (!f) return 0;
  }
  if (!has_aes && !has_aea) return 1;
  uint64_t got_s[SW ? SW : 1], all_en[SW ? SW : 1], stut_s[SW ? SW : 1];
  if (has_aes) memset(got_s, 0, sizeof got_s);
  if (has_aea) { memset(all_en, 0xFF, sizeof all_en); if (!all_wf) memset(stut_s, 0, sizeof stut_s); }
  for (uint32_t k = 0; k < kn; k++) {
    uint32_t u = cm[k], su = gc_s(C, u);
    const uint64_t *sb = sbits + (uint64_t)su * (uint64_t)SW;
    if (has_aes) for (int sw = 0; sw < SW; sw++) got_s[sw] |= sb[sw];
    if (has_aea) {
      for (int sw = 0; sw < SW; sw++) all_en[sw] &= sb[sw];
      if (!all_wf && (!has_eaa || eaa_ok(su, NULL, C->eaa))) {
        int ltu = gc_lt(C, u), has_st = C->K == 1;
        for (int ki = 0; !has_st && ki < gc_deg(C, ltu); ki++) {
          uint32_t wu = gc_id(C, su, gc_nx(C, ltu, ki));
          has_st = wu != NONE && C->gcomp[wu] == cid;
        }
        if (has_st) for (int sw = 0; sw < SW; sw++) stut_s[sw] |= sb[sw];
      }
    }
  }
  if (has_aes) for (int sw = 0; sw < SW; sw++) if ((got_s[sw] & aes_m[sw]) != aes_m[sw]) return 0;
  if (!has_aea) return 1;
  uint32_t got_a[EW ? EW : 1];
  memset(got_a, 0, sizeof got_a);
  for (int i = 0; i < C->aea[0]; i++) {
    int a = C->aea[1 + i];
    if (G->ap_kind[a] == 1) { int e = G->ap_en[a]; if (!((all_en[e >> 6] >> (e & 63)) & 1u)) got_a[a >> 5] |= 1u << (a & 31); }
    else if (G->ap_kind[a] == 0) { int st = GSP + G->ap_stut[a]; if ((stut_s[st >> 6] >> (st & 63)) & 1u) got_a[a >> 5] |= 1u << (a & 31); }
  }
  int sat = 1;
  for (int ew = 0; ew < EW; ew++) if ((got_a[ew] & req_a[ew]) != req_a[ew]) { sat = 0; break; }
  for (uint32_t k = 0; k < kn && !sat; k++) {
    uint32_t u = cm[k], su = gc_s(C, u);
    int ltu = gc_lt(C, u), deg = gc_deg(C, ltu);
    const uint32_t *r2 = adj(su);
    for (uint32_t x = 0; x < r2[0]; x++) {
      const uint32_t *ed = r2 + 1 + (uint64_t)x * ES;
      if (has_eaa && !eaa_ok(su, ed, C->eaa)) continue;
      int in_c = 0;
      if (C->K == 1) in_c = C->gcomp[ed[0]] == cid;
      else for (int ki = 0; ki < deg && !in_c; ki++) { uint32_t wu = gc_id(C, ed[0], gc_nx(C, ltu, ki)); in_c = wu != NONE && C->gcomp[wu] == cid; }
      if (!in_c) continue;
      for (int ew = 0; ew < EW; ew++) got_a[ew] |= ed[1 + ew];
      sat = 1;
      for (int ew = 0; ew < EW; ew++) if ((got_a[ew] & req_a[ew]) != req_a[ew]) { sat = 0; break; }
      if (sat) break;
    }
  }
  return sat;
}

static int gscc_sf(const gctx_t *C, uint32_t cid, const uint32_t *cm, uint32_t kn,
                   const uint64_t *aes_m, const uint64_t *wf_en_m, const uint32_t *req_a, int all_wf,
                   uint64_t *bad_e_m) {
  const tl_glive *G = tl_spec.glive;
  int has_aes = C->aes[0] > 0, has_aea = C->aea[0] > 0, has_eaa = C->eaa[0] > 0, nsf = C->sf[0], EW = ES - 1;
  if (kn == 1) {
    uint32_t v = cm[0], s = gc_s(C, v);
    if (!gc_self(C, gc_lt(C, v)) || (has_eaa && !eaa_ok(s, NULL, C->eaa))) return 0;
    if (C->K > 1) for (int p = 0; p < C->np; p++) if (!C->ful[(uint64_t)gc_t(C, v) * (uint64_t)C->np + (uint64_t)p]) return 0;
    if (has_aes && !eas_ok(s, aes_m)) return 0;
    if (has_aea) {
      if (all_wf) {
        const uint64_t *sb = sbits + (uint64_t)s * (uint64_t)SW;
        for (int sw = 0; sw < SW; sw++) if (sb[sw] & wf_en_m[sw]) return 0;
      } else for (int i = 0; i < C->aea[0]; i++) if (!gabit(s, NULL, C->aea[1 + i])) return 0;
    }
    for (int f = 0; f < nsf; f++) {
      int e = C->sf[1 + 2 * f], a = C->sf[2 + 2 * f];
      if (!sbit(s, e) && !gabit(s, NULL, a)) return 0;
    }
    return 1;
  }
  if (C->K > 1) for (int p = 0; p < C->np; p++) {
    int f = 0;
    for (uint32_t k = 0; k < kn && !f; k++) f = C->ful[(uint64_t)gc_t(C, cm[k]) * (uint64_t)C->np + (uint64_t)p];
    if (!f) return 0;
  }
  uint64_t got_s[SW ? SW : 1], all_en[SW ? SW : 1], stut_s[SW ? SW : 1];
  int need_stut = (has_aea && !all_wf) || (nsf && G->nstut);
  if (has_aes) memset(got_s, 0, sizeof got_s);
  memset(all_en, 0xFF, sizeof all_en);
  if (need_stut) memset(stut_s, 0, sizeof stut_s);
  for (uint32_t k = 0; k < kn; k++) {
    uint32_t u = cm[k], su = gc_s(C, u);
    const uint64_t *sb = sbits + (uint64_t)su * (uint64_t)SW;
    if (has_aes) for (int sw = 0; sw < SW; sw++) got_s[sw] |= sb[sw];
    for (int sw = 0; sw < SW; sw++) all_en[sw] &= sb[sw];
    if (need_stut && (!has_eaa || eaa_ok(su, NULL, C->eaa))) {
      int ltu = gc_lt(C, u), has_st = C->K == 1;
      for (int ki = 0; !has_st && ki < gc_deg(C, ltu); ki++) {
        uint32_t wu = gc_id(C, su, gc_nx(C, ltu, ki));
        has_st = wu != NONE && C->gcomp[wu] == cid;
      }
      if (has_st) for (int sw = 0; sw < SW; sw++) stut_s[sw] |= sb[sw];
    }
  }
  if (has_aes) for (int sw = 0; sw < SW; sw++) if ((got_s[sw] & aes_m[sw]) != aes_m[sw]) return 0;
  uint32_t got_a[EW ? EW : 1], req_tot[EW ? EW : 1];
  memset(got_a, 0, sizeof got_a);
  for (int ew = 0; ew < EW; ew++) req_tot[ew] = req_a[ew];
  for (int i = 0; i < C->aea[0]; i++) {
    int a = C->aea[1 + i];
    if (G->ap_kind[a] == 1) { int e = G->ap_en[a]; if (!((all_en[e >> 6] >> (e & 63)) & 1u)) got_a[a >> 5] |= 1u << (a & 31); }
    else if (G->ap_kind[a] == 0) { int st = GSP + G->ap_stut[a]; if ((stut_s[st >> 6] >> (st & 63)) & 1u) got_a[a >> 5] |= 1u << (a & 31); }
  }
  for (int f = 0; f < nsf; f++) {
    int e = C->sf[1 + 2 * f], a = C->sf[2 + 2 * f];
    if ((all_en[e >> 6] >> (e & 63)) & 1u) continue;
    req_tot[a >> 5] |= 1u << (a & 31);
    if (G->ap_kind[a] == 1) { int en = G->ap_en[a]; if (!((all_en[en >> 6] >> (en & 63)) & 1u)) got_a[a >> 5] |= 1u << (a & 31); }
    else if (G->ap_kind[a] == 0) { int st = GSP + G->ap_stut[a]; if ((stut_s[st >> 6] >> (st & 63)) & 1u) got_a[a >> 5] |= 1u << (a & 31); }
  }
  int sat = 1;
  for (int ew = 0; ew < EW; ew++) if ((got_a[ew] & req_tot[ew]) != req_tot[ew]) { sat = 0; break; }
  for (uint32_t k = 0; k < kn && !sat; k++) {
    uint32_t u = cm[k], su = gc_s(C, u);
    int ltu = gc_lt(C, u), deg = gc_deg(C, ltu);
    const uint32_t *r2 = adj(su);
    for (uint32_t x = 0; x < r2[0]; x++) {
      const uint32_t *ed = r2 + 1 + (uint64_t)x * ES;
      if (has_eaa && !eaa_ok(su, ed, C->eaa)) continue;
      int in_c = 0;
      if (C->K == 1) in_c = C->gcomp[ed[0]] == cid;
      else for (int ki = 0; ki < deg && !in_c; ki++) { uint32_t wu = gc_id(C, ed[0], gc_nx(C, ltu, ki)); in_c = wu != NONE && C->gcomp[wu] == cid; }
      if (!in_c) continue;
      for (int ew = 0; ew < EW; ew++) got_a[ew] |= ed[1 + ew];
      sat = 1;
      for (int ew = 0; ew < EW; ew++) if ((got_a[ew] & req_tot[ew]) != req_tot[ew]) { sat = 0; break; }
      if (sat) break;
    }
  }
  if (sat) return 1;
  for (int ew = 0; ew < EW; ew++) if ((got_a[ew] & req_a[ew]) != req_a[ew]) return 0;
  memset(bad_e_m, 0, (size_t)(SW ? SW : 1) * sizeof(uint64_t));
  for (int f = 0; f < nsf; f++) {
    int e = C->sf[1 + 2 * f], a = C->sf[2 + 2 * f];
    if (!((all_en[e >> 6] >> (e & 63)) & 1u) && !((got_a[a >> 5] >> (a & 31)) & 1u))
      bad_e_m[e >> 6] |= 1ull << (e & 63);
  }
  return -1;
}

static __attribute__((noinline)) int gcheck_sf_run(
    const gctx_t *C, uint32_t *gidx, uint32_t *gstk, uint32_t *gcomp, gframe_t *gcs,
    const uint8_t *reach, const int *t_univ, int t0, int has_eas, int has_eaa, int all_wf,
    const uint64_t *aes_m, const uint64_t *eas_m, const uint64_t *wf_en_m, const uint32_t *req_a,
    uint8_t **acc_bits_p, uint64_t *abcap_p, uint32_t **work_p, uint32_t **outb_p, uint32_t **sb_p,
    uint64_t *wcap_p, gseg_t **segs_p, uint64_t *segcap_p, uint32_t *max_cid_p) {
  uint32_t nn = C->nn;
  int K = C->K, nt = C->nt;
  const int *eaa = C->eaa;
  const int *const *acc_nx = C->acc_nx;
  const uint32_t *id = C->id, *gst = C->gst, *gtn = C->gtn;
  if ((uint64_t)nn + 1 > *wcap_p) {
    *wcap_p = (uint64_t)nn + 1;
    *work_p = realloc(*work_p, *wcap_p * 4);
    *outb_p = realloc(*outb_p, *wcap_p * 4);
    *sb_p = realloc(*sb_p, *wcap_p * 4);
    if (!*work_p || !*outb_p || !*sb_p) { perror("realloc"); exit(75); }
  }
  uint32_t *work = *work_p, *outb = *outb_p, *sb = *sb_p;
  memset(gidx, 0, (size_t)nn * 4); memset(gcomp, 0, (size_t)nn * 4);
  uint32_t nw = 0;
  if (K == 1) {
    for (uint32_t r = 0; r < nn; r++) {
      int ok = t_univ[t0] ? (parent[r] != HOLE) : ((reach[((uint64_t)r * (uint64_t)nt + (uint64_t)t0) >> 3] >> (((uint64_t)r * (uint64_t)nt + (uint64_t)t0) & 7)) & 1u);
      if (ok && (!has_eas || eas_ok(r, eas_m))) { work[nw++] = r; gcomp[r] = 1; }
    }
  } else {
    for (uint32_t r = 0; r < nn; r++) { work[nw++] = r; gcomp[r] = 1; }
  }
  uint32_t tagc = 1;
  uint64_t nseg = 0;
  int any_acc = 0;
  if (nw) {
    if (!*segcap_p) { *segcap_p = 64; *segs_p = malloc(*segcap_p * sizeof(gseg_t)); if (!*segs_p) { perror("malloc"); exit(75); } }
    (*segs_p)[nseg++] = (gseg_t){0, nw, 1};
  }
  while (nseg) {
    gseg_t sg = (*segs_p)[--nseg];
    uint32_t tg = sg.tg, cnt = 0, top = 0, outn = 0, nb = 0;
    for (uint32_t ri = 0; ri < sg.n; ri++) {
      uint32_t r = work[sg.s + ri];
      if (gidx[r]) continue;
      uint32_t csp = 0;
      gidx[r] = ++cnt; gcs[csp++] = (gframe_t){r, cnt, 0}; gstk[top++] = r;
      while (csp) {
        uint32_t v = gcs[csp - 1].v, w = NONE;
        if (K == 1) {
          const uint32_t *rec = adj(v);
          if (gcs[csp - 1].pos < rec[0]) {
            const uint32_t *ed = rec + 1 + gcs[csp - 1].pos++ * ES;
            uint32_t s1 = ed[0];
            if (gcomp[s1] != tg || (has_eaa && !eaa_ok(v, ed, eaa))) continue;
            w = s1;
          }
        } else {
          uint32_t s = gst[v];
          int lt = (int)gtn[v], deg = acc_nx[lt][0];
          const uint32_t *rec = adj(s);
          if (gcs[csp - 1].pos < (uint64_t)(rec[0] + 1) * (uint64_t)deg) {
            uint64_t pos = gcs[csp - 1].pos++;
            int64_t x = (int64_t)(pos / (uint64_t)deg) - 1;
            int ki = (int)(pos % (uint64_t)deg);
            const uint32_t *ed = x < 0 ? NULL : rec + 1 + (uint64_t)x * ES;
            if (ki == 0 && has_eaa && !eaa_ok(s, ed, eaa)) { gcs[csp - 1].pos += (uint64_t)(deg - 1); continue; }
            w = id[(uint64_t)(x < 0 ? s : ed[0]) * (uint64_t)K + (uint64_t)acc_nx[lt][1 + ki]];
            if (w == NONE || gcomp[w] != tg) continue;
          }
        }
        if (w != NONE) {
          if (!gidx[w]) { gidx[w] = ++cnt; gstk[top++] = w; gcs[csp++] = (gframe_t){w, cnt, 0}; }
          else if (gidx[w] < gcs[csp - 1].low) gcs[csp - 1].low = gidx[w];
          continue;
        }
        uint32_t vlow = gcs[--csp].low;
        if (csp && vlow < gcs[csp - 1].low) gcs[csp - 1].low = vlow;
        if (vlow != gidx[v]) continue;
        if (tagc >= NONE - 1) tl_fail(75 | TL_LOCAL, "liveness: too many SCCs");
        uint32_t cid = ++tagc, u;
        sb[nb++] = outn;
        do { u = gstk[--top]; gcomp[u] = cid; outb[outn++] = u; } while (u != v);
      }
    }
    memcpy(work + sg.s, outb, (size_t)outn * 4);
    sb[nb] = outn;
    for (uint32_t c = 0; c < nb; c++) {
      uint32_t *cm = work + sg.s + sb[c], kn = sb[c + 1] - sb[c], cid = gcomp[cm[0]];
      uint64_t bad_e_m[SW ? SW : 1];
      int res = gscc_sf(C, cid, cm, kn, aes_m, wf_en_m, req_a, all_wf, bad_e_m);
      if (res == 1) {
        if ((uint64_t)(cid >> 3) >= *abcap_p) {
          uint64_t nc_ = ((uint64_t)(cid >> 3) + 1) * 2;
          *acc_bits_p = realloc(*acc_bits_p, nc_); memset(*acc_bits_p + *abcap_p, 0, nc_ - *abcap_p); *abcap_p = nc_;
        }
        (*acc_bits_p)[cid >> 3] |= (uint8_t)(1u << (cid & 7));
        any_acc = 1;
      } else if (res < 0) {
        uint32_t keep = 0;
        for (uint32_t i = 0; i < kn; i++) {
          uint32_t u = cm[i];
          if (eas_ok(gc_s(C, u), bad_e_m)) { cm[keep++] = u; gidx[u] = 0; }
          else gcomp[u] = 0;
        }
        if (keep) {
          if (nseg == *segcap_p) { *segcap_p *= 2; *segs_p = realloc(*segs_p, *segcap_p * sizeof(gseg_t)); if (!*segs_p) { perror("realloc"); exit(75); } }
          (*segs_p)[nseg++] = (gseg_t){sg.s + sb[c], keep, cid};
        }
      }
    }
  }
  *max_cid_p = tagc;
  return any_acc;
}

static void gcheck(uint64_t N) {
  const tl_glive *G = tl_spec.glive;
  const int *P = G->os;
  int nos = *P++, EW = ES - 1;
  uint64_t scap = N + 1, abcap = 0, wcap = 0, segcap = 0;
  uint32_t *gidx = malloc(scap * 4), *gstk = malloc(scap * 4), *gcomp = malloc(scap * 4);
  uint32_t *work = NULL, *outb = NULL, *sb = NULL;
  gframe_t *gcs = malloc(scap * sizeof(gframe_t));
  gseg_t *segs = NULL;
  uint8_t *acc_bits = NULL;
  for (int o = 0; o < nos; o++) {
    int nt = *P++, ni = *P++, np = *P++, tab = nt >= 0, nscc = 1, t0_def[1] = {0}, univ_def[1] = {1};
    const int *cons = NULL, *t_univ = univ_def, *ful = NULL, **nx = NULL, **scc_nodes = NULL;
    int *scc_sz = NULL;
    if (tab) {
      cons = P; P += nt; t_univ = P; P += nt;
      nx = malloc(((size_t)nt + 1) * sizeof(int *));
      for (int t = 0; t < nt; t++) { nx[t] = P; P += 1 + P[0]; }
      ful = P; P += (size_t)nt * (size_t)np;
      nscc = *P++;
      scc_nodes = malloc(((size_t)nscc + 1) * sizeof(int *));
      scc_sz = malloc(((size_t)nscc + 1) * 4);
      for (int j = 0; j < nscc; j++) { scc_sz[j] = *P++; scc_nodes[j] = P; P += scc_sz[j]; }
    } else {
      nt = 1; ni = 1; np = 0;
      scc_nodes = malloc(sizeof(int *)); scc_sz = malloc(4);
      scc_sz[0] = 1; scc_nodes[0] = t0_def;
    }
    int npem = *P++;
    const int *pems = P;
    for (int i = 0; i < npem; i++) {
      for (int k = 0; k < 4; k++) P += 1 + P[0];
      P += 1 + 2 * P[0];
    }
    if (!nscc || !npem) { free(nx); free(scc_nodes); free(scc_sz); continue; }
    uint8_t *reach = NULL;
    if (tab) {
      int need_bfs = 0;
      for (int j = 0; j < nscc && !need_bfs; j++) for (int k = 0; k < scc_sz[j] && !need_bfs; k++) if (!t_univ[scc_nodes[j][k]]) need_bfs = 1;
      if (need_bfs) {
        uint64_t M = N * (uint64_t)nt;
        if (M >= NONE) tl_fail(75 | TL_LOCAL, "liveness: behaviour graph too large");
        reach = calloc((M + 7) >> 3, 1);
        uint8_t *u_nx = calloc((size_t)nt, 1);
        for (int u = 0; u < nt; u++) if (t_univ[u]) for (int k = 0; k < nx[u][0]; k++) if (!t_univ[nx[u][1 + k]]) u_nx[nx[u][1 + k]] = 1;
        u32v_t rq = {0};
        for (int t = 0; t < nt; t++) if (u_nx[t]) for (uint64_t s = 0; s < N; s++) if (parent[s] != HOLE && (cons[t] < 0 || sbit(s, cons[t]))) {
          uint32_t k = (uint32_t)(s * (uint64_t)nt + (uint64_t)t);
          reach[k >> 3] |= (uint8_t)(1u << (k & 7)); u32v_push(&rq, k);
        }
        free(u_nx);
        for (uint64_t s = 0; s < ninit; s++) for (int t = 0; t < ni; t++) if (!t_univ[t] && (cons[t] < 0 || sbit(s, cons[t]))) {
          uint32_t k = (uint32_t)(s * (uint64_t)nt + (uint64_t)t);
          if (!(reach[k >> 3] >> (k & 7) & 1u)) { reach[k >> 3] |= (uint8_t)(1u << (k & 7)); u32v_push(&rq, k); }
        }
        for (uint64_t h = 0; h < rq.n; h++) {
          uint32_t u = rq.p[h], s = u / (uint32_t)nt;
          const int *ntx = nx[u % (uint32_t)nt];
          const uint32_t *rec = adj(s);
          for (int64_t x = -1; x < (int64_t)rec[0]; x++) {
            uint32_t s1 = x < 0 ? s : rec[1 + (uint64_t)x * ES];
            for (int k = 0; k < ntx[0]; k++) {
              int t1 = ntx[1 + k];
              if (t_univ[t1] || (cons[t1] >= 0 && !sbit(s1, cons[t1]))) continue;
              uint32_t w = s1 * (uint32_t)nt + (uint32_t)t1;
              if (!(reach[w >> 3] >> (w & 7) & 1u)) { reach[w >> 3] |= (uint8_t)(1u << (w & 7)); u32v_push(&rq, w); }
            }
          }
        }
        free(rq.p);
      }
    }
#define IS_REACH(s_, t_) (t_univ[t_] ? (parent[s_] != HOLE) : ((reach[((uint64_t)(s_) * (uint64_t)nt + (uint64_t)(t_)) >> 3] >> (((uint64_t)(s_) * (uint64_t)nt + (uint64_t)(t_)) & 7)) & 1u))
    int *tloc = malloc((size_t)nt * 4);
    for (int sj = 0; sj < nscc; sj++) {
      int K = scc_sz[sj], **acc_nx = NULL;
      const int *tmap = scc_nodes[sj];
      uint8_t *t_self = NULL;
      for (int t = 0; t < nt; t++) tloc[t] = -1;
      for (int lt = 0; lt < K; lt++) tloc[tmap[lt]] = lt;
      if (K > 1) {
        acc_nx = malloc((size_t)K * sizeof(int *)); t_self = calloc((size_t)K, 1);
        for (int lt = 0; lt < K; lt++) {
          const int *ntx = nx[tmap[lt]];
          int *an = malloc(((size_t)ntx[0] + 1) * 4), cnt = 0;
          for (int k = 0; k < ntx[0]; k++) { int lt1 = tloc[ntx[1 + k]]; if (lt1 >= 0) { an[1 + cnt++] = lt1; if (lt1 == lt) t_self[lt] = 1; } }
          an[0] = cnt; acc_nx[lt] = an;
        }
      }
      const int *pm = pems;
      for (int pi = 0; pi < npem; pi++) {
        const int *aes = pm, *eas = aes + 1 + aes[0], *aea = eas + 1 + eas[0], *eaa = aea + 1 + aea[0], *sf = eaa + 1 + eaa[0];
        pm = sf + 1 + 2 * sf[0];
        uint64_t aes_m[SW ? SW : 1], eas_m[SW ? SW : 1], wf_en_m[SW ? SW : 1];
        uint32_t req_a[EW ? EW : 1];
        memset(aes_m, 0, sizeof aes_m); memset(eas_m, 0, sizeof eas_m); memset(wf_en_m, 0, sizeof wf_en_m); memset(req_a, 0, sizeof req_a);
        for (int i = 0; i < aes[0]; i++) aes_m[aes[1 + i] >> 6] |= 1ull << (aes[1 + i] & 63);
        for (int i = 0; i < eas[0]; i++) eas_m[eas[1 + i] >> 6] |= 1ull << (eas[1 + i] & 63);
        int all_wf = 1, has_eas = eas[0] > 0, has_eaa = eaa[0] > 0, nsf = sf[0];
        for (int i = 0; i < aea[0]; i++) {
          int a = aea[1 + i];
          req_a[a >> 5] |= 1u << (a & 31);
          if (G->ap_kind[a] == 1) wf_en_m[G->ap_en[a] >> 6] |= 1ull << (G->ap_en[a] & 63);
          else all_wf = 0;
        }
        uint32_t nn = (uint32_t)N, *id = NULL, *gst = NULL, *gtn = NULL;
        if (K > 1) {
          uint64_t MK = N * (uint64_t)K, cap = 1024;
          if (MK >= NONE) tl_fail(75 | TL_LOCAL, "liveness: behaviour graph too large");
          id = malloc(MK * 4); memset(id, 0xFF, MK * 4);
          gst = malloc(cap * 4); gtn = malloc(cap * 4); nn = 0;
          for (uint64_t s = 0; s < N; s++) if (!has_eas || eas_ok((uint32_t)s, eas_m)) for (int lt = 0; lt < K; lt++) if (IS_REACH(s, tmap[lt])) {
            if (nn == cap) { cap *= 2; gst = realloc(gst, cap * 4); gtn = realloc(gtn, cap * 4); }
            id[s * (uint64_t)K + (uint64_t)lt] = nn; gst[nn] = (uint32_t)s; gtn[nn] = (uint32_t)lt; nn++;
          }
          if ((uint64_t)nn + 1 > scap) {
            scap = (uint64_t)nn + 1;
            gidx = realloc(gidx, scap * 4); gstk = realloc(gstk, scap * 4);
            gcomp = realloc(gcomp, scap * 4); gcs = realloc(gcs, scap * sizeof(gframe_t));
          }
        }
        gctx_t C = {N, tab, nt, ni, np, K, cons, ful, tmap, tloc, nx, (const int *const *)acc_nx, t_self, id, gst, gtn, gcomp, aes, aea, eaa, sf, nn};
        int any_acc = 0, t0 = tmap[0];
        uint32_t max_cid = 0;
        if (acc_bits) memset(acc_bits, 0, abcap);
        if (!nsf) {
          memset(gidx, 0, (size_t)nn * 4); memset(gcomp, 0xFF, (size_t)nn * 4);
          uint32_t cnt = 0, top = 0, ncomp = 0;
          for (uint32_t r = 0; r < nn; r++) {
            if (gidx[r] || (K == 1 && (!IS_REACH(r, t0) || (has_eas && !eas_ok(r, eas_m))))) continue;
            uint32_t csp = 0;
            gidx[r] = ++cnt; gcs[csp++] = (gframe_t){r, cnt, 0}; gstk[top++] = r;
            while (csp) {
              uint32_t v = gcs[csp - 1].v, w = NONE;
              if (K == 1) {
                const uint32_t *rec = adj(v);
                if (gcs[csp - 1].pos < rec[0]) {
                  const uint32_t *ed = rec + 1 + gcs[csp - 1].pos++ * ES;
                  uint32_t s1 = ed[0];
                  if (!IS_REACH(s1, t0) || (has_eas && !eas_ok(s1, eas_m)) || (has_eaa && !eaa_ok(v, ed, eaa))) continue;
                  w = s1;
                }
              } else {
                uint32_t s = gst[v];
                int lt = (int)gtn[v], deg = acc_nx[lt][0];
                const uint32_t *rec = adj(s);
                if (gcs[csp - 1].pos < (uint64_t)(rec[0] + 1) * (uint64_t)deg) {
                  uint64_t pos = gcs[csp - 1].pos++;
                  int64_t x = (int64_t)(pos / (uint64_t)deg) - 1;
                  int ki = (int)(pos % (uint64_t)deg);
                  const uint32_t *ed = x < 0 ? NULL : rec + 1 + (uint64_t)x * ES;
                  if (ki == 0 && has_eaa && !eaa_ok(s, ed, eaa)) { gcs[csp - 1].pos += (uint64_t)(deg - 1); continue; }
                  w = id[(uint64_t)(x < 0 ? s : ed[0]) * (uint64_t)K + (uint64_t)acc_nx[lt][1 + ki]];
                  if (w == NONE) continue;
                }
              }
              if (w != NONE) {
                if (!gidx[w]) { gidx[w] = ++cnt; gstk[top++] = w; gcs[csp++] = (gframe_t){w, cnt, 0}; }
                else if (gcomp[w] == NONE && gidx[w] < gcs[csp - 1].low) gcs[csp - 1].low = gidx[w];
                continue;
              }
              uint32_t vlow = gcs[--csp].low;
              if (csp && vlow < gcs[csp - 1].low) gcs[csp - 1].low = vlow;
              if (vlow != gidx[v]) continue;
              uint32_t cid = ncomp++, top0 = top, u;
              do { u = gstk[--top]; gcomp[u] = cid; } while (u != v);
              if (gscc_ok(&C, cid, gstk + top, top0 - top, aes_m, wf_en_m, req_a, all_wf)) {
                if ((uint64_t)(cid >> 3) >= abcap) {
                  uint64_t nc_ = ((uint64_t)(cid >> 3) + 1) * 2;
                  acc_bits = realloc(acc_bits, nc_); memset(acc_bits + abcap, 0, nc_ - abcap); abcap = nc_;
                }
                acc_bits[cid >> 3] |= (uint8_t)(1u << (cid & 7));
                any_acc = 1;
              }
            }
          }
          max_cid = ncomp;
        } else {
          any_acc = gcheck_sf_run(&C, gidx, gstk, gcomp, gcs, reach, t_univ, t0, has_eas, has_eaa, all_wf,
                                  aes_m, eas_m, wf_en_m, req_a, &acc_bits, &abcap, &work, &outb, &sb,
                                  &wcap, &segs, &segcap, &max_cid);
        }
        if (any_acc) {
          uint64_t need = ((uint64_t)max_cid >> 3) + 1;
          if (need > abcap) {
            acc_bits = realloc(acc_bits, need);
            if (!acc_bits) { perror("realloc"); exit(75); }
            memset(acc_bits + abcap, 0, need - abcap);
            abcap = need;
          }
          glasso_emit(&C, acc_bits);
        }
        free(id); free(gst); free(gtn);
      }
      if (acc_nx) { for (int lt = 0; lt < K; lt++) free(acc_nx[lt]); free(acc_nx); free(t_self); }
    }
#undef IS_REACH
    free(tloc); free(reach); free(nx); free(scc_nodes); free(scc_sz);
  }
  free(acc_bits); free(gidx); free(gstk); free(gcomp); free(gcs); free(work); free(outb); free(sb); free(segs);
}

static void live_check(void) {
  uint64_t N = atomic_load(&nalloc);
  printf("Checking temporal properties for the complete state space with %llu total distinct states\n", (unsigned long long)N);
  fflush(stdout);
  gcheck(N);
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
static _Atomic uint64_t dnext, dbk, drk, dnew_n, dout_n, ev_key = UINT64_MAX, dwr, drd, dlive, dpeak;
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
  PHC(PH_MAX, st, (tl_spec.maxv(st, r), 0));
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
  if (!djon) return;
  disk_fail();
}

static __attribute__((noinline)) void dcheck(const uint8_t *w, uint64_t g) {
  if (sigsetjmp(djb, 1)) {
#ifdef TLAC_LAZY_FCN
    tl_keep_lazy = 0; tl_no_cache = 0;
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
  if (k >= 0) {
    djon = 0;
    dmerging = 0;
    lvl_viol_record_slots(LV_INV, k, 0, (int64_t)head_ix, st);
    return;
  }
  if (NMAX) dmax_eval(st, (uint64_t)dL + 1, g, w);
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
  if (sigsetjmp(djb, 1)) {
#ifdef TLAC_LAZY_FCN
    tl_keep_lazy = 0; tl_no_cache = 0;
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

static void dread_parent(uint64_t p, V *s) {
  uint64_t rb[(RS + 7) / 8];
  dread(flfd[dL], rb, RS, p * RS);
  unpack((const uint32_t *)((const uint8_t *)rb + DWO), s);
}

static const uint32_t *dreplay_prep(uint64_t p) {
  static __thread uint64_t *pb;
  free(pb);
  pb = dalloc(RS + 8);
  dread(flfd[dtl], pb, RS, p * RS);
  uint64_t vk = dk, g0 = tstat_get(&tstat[tid].gen);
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
  else { tl_keep_lazy = 0; tl_no_cache = 0; }
#endif
  tl_nested_hook = NULL;
  dcollect = 0;
  ocap = sv;
  tstat_set(&tstat[tid].gen, g0);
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
    if (NMAX) { int64_t r[NMAX]; PHC(PH_MAX, st, (tl_spec.maxv(st, r), 0)); }
  } else {
    uint64_t p = E >> 25;
    dread(flfd[dL], rb, RS, p * RS);
    dimm = 1;
    expand(p, (const uint32_t *)((const uint8_t *)rb + DWO));
  }
  tl_fail(75 | TL_LOCAL, "TLAC_DISK: a violation found on disk did not reproduce");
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

static void dprint_trace_vars(int64_t last, const V *extra_vars) {
  uint32_t *ws = dalloc((size_t)(dtl + 1) * DWS);
  uint64_t pos = (uint64_t)last, rb[(RS + 7) / 8];
  for (int l = dtl; l >= 0; l--) {
    dread(flfd[l], rb, RS, pos * RS);
    memcpy(ws + (size_t)l * DW, (const uint8_t *)rb + DWO, DWS);
    pos = dgen((const uint8_t *)rb) >> 24;
  }
  for (int l = 0; l <= dtl; l++) print_packed(l + 1, ws + (size_t)l * DW, l == 0);
  if (extra_vars) print_vars(dtl + 2, extra_vars, 0);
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
  if (sigsetjmp(djb, 1)) {
#ifdef TLAC_LAZY_FCN
    tl_keep_lazy = 0; tl_no_cache = 0;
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
  if (n >= (1ull << 39)) tl_fail(75 | TL_LOCAL, "TLAC_DISK: more than 2^39 states in one level");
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
  if (lvl_viol.kind) {
    dshow = dprev + nn + atomic_load(&dout_n);
    in_search = 1;
    dtl = dL;
    lvl_viol_report();
  }
  if (E != UINT64_MAX) dreport(E);
  uint64_t tot = 0;
  for (int r = 0; r < dP; r++) { droff[r] = tot; tot += atomic_load(&drlen[r]) / RS; dlive_add((int64_t)atomic_load(&drlen[r])); }
  if (tot != nn) tl_fail(75 | TL_LOCAL, "TLAC_DISK: lost states");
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
  atomic_store(&dout_n, 0);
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
  if (sigsetjmp(so_jb, 1)) { so_armed = 0; tl_fail_so(); }
  so_armed = 1;
  tl_thread_init();
  tl_flush_hook = disk_fail;
  ocap = 2;
  dbcap = dbcap0;
  dbuf = dmap(dbcap * RS);
  dkva = dmap(dbcap * sizeof(dkv_t));
  dkvt = dmap(dbcap * sizeof(dkv_t));
  drbuf = dalloc((size_t)DCH * RS);
#ifndef TLAC_NOFAST
  if (!tl_spec.view && (tl_spec.nsym || ALL_TYPED || NW > 4)) {
    if (NW == 1) { rflt1 = dalloc(RFLT_N * 4); rflt_on = 1; }
    else if (NW == 2) { rflt2 = dalloc(RFLT_N * 8); rflt_on = 1; }
    else if (NW >= 1 && NW <= 4) { rflt4 = dalloc(RFLT4_N * 16); rflt_on = 1; }
    else if (NW > 4) {
      uint32_t wn = NW > 32 ? RFLT_W_S : RFLT_W_N;
      rflt_wh = dalloc((size_t)wn * sizeof(uint64_t));
      rflt_ww = dalloc((size_t)wn * (size_t)NW * sizeof(uint32_t));
      rflt_wm = wn - 1u;
      rflt_on = 1;
    }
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
  tstat_add(&tstat[tid].gen, 1);
  uint64_t k = cur_succ++;
  if (dprobe) { if (k == dvk) dvact = tl_actseq; return; }
  if (k >= DKMAX) tl_fail(75 | TL_LOCAL, "TLAC_DISK: a state has more than %llu successors", (unsigned long long)(DKMAX - 1));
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
      {
        V rs[2 * NS], *cs = s1;
        if (tl_spec.pack) {
          uint32_t w_c[NW ? NW : 1];
          int pk_ok = tl_spec.pack(s1, w_c);
          if (!pk_ok && tl_spec.reunbox) {
            memcpy(rs, s1, 2 * (size_t)NS * sizeof(V));
            if (tl_spec.reunbox(rs) && tl_spec.pack(rs, w_c)) { cs = rs; pk_ok = 1; }
          }
          if (!pk_ok) {
            if (dimm) outside(s1, 0, 1);
            else {
              V b[NV ? NV : 1];
              tl_spec.boxall(s1, b);
              int kk = PHC(PH_INV, s1, tl_spec.invb(b));
              if (kk < 0) tl_fail(75, "a state outside the types derived from the invariants satisfies the invariants");
              lvl_viol_record_vars(LV_INV, kk, 1, (int64_t)head_ix, b);
            }
            goto rel;
          }
        }
        int kk = PHC(PH_INV, cs, tl_spec.inv(cs));
        if (kk >= 0) {
          if (dimm) violated_inv(kk, (int64_t)head_ix, cs);
          else lvl_viol_record_slots(LV_INV, kk, 0, (int64_t)head_ix, cs);
          goto rel;
        }
        kk = PHC(PH_ACT, cs, tl_spec.act(s0, cs));
        if (kk >= 0) {
          if (dimm) violated_act(kk, (int64_t)head_ix, cs);
          else lvl_viol_record_slots(LV_ACT, kk, 0, (int64_t)head_ix, cs);
        }
      }
    rel:
      TL_REL0(m);
      demit = 0;
      return;
    }
    TL_REL0(m);
  }
  V psb[NS], *ps;
  uint32_t w[NW ? NW : 1];
  w[0] = 0;
  int ok = persist_and_pack(s1, psb, &ps, w, 0, 0);
  if (!ok) {
    if (dcollect) { demit = 0; return; }
    if (dimm) outside(s1, 0, 0);
    if (tl_spec.view) {
      uint64_t vm = TL_MARK();
      (void)tl_persist(v_norm(PHC(PH_VIEW, s1, tl_spec.view(s1))));
      TL_REL0(vm);
    }
    atomic_fetch_add_explicit(&dout_n, 1, memory_order_relaxed);
    uint64_t m = TL_MARK();
    V b[NV ? NV : 1];
    tl_spec.boxall(s1, b);
    int kk = PHC(PH_INV, s1, tl_spec.invb(b));
    if (kk < 0) tl_fail(75, "a state outside the types derived from the invariants satisfies the invariants");
    lvl_viol_record_vars(LV_INV, kk, 1, (int64_t)head_ix, b);
    TL_REL0(m);
    demit = 0;
    return;
  }
  V vw = 0;
  if (tl_spec.view) {
    uint64_t vm = TL_MARK();
    vw = tl_persist(v_norm(PHC(PH_VIEW, ps, tl_spec.view(ps))));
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
    if (kk >= 0) {
      if (dimm) violated_act(kk, (int64_t)head_ix, s1);
      else lvl_viol_record_slots(LV_ACT, kk, 0, (int64_t)head_ix, s1);
    }
    TL_REL0(m);
  }
  demit = 0;
}

static void oracle_disk_sample(void) {
  int nl = bfsdone ? nlev : dL;
  uint8_t *rb = dalloc((size_t)DCH * RS);
  if (NMAX && bfsdone) {
    for (int l = 0; l < nlev; l++) {
      for (uint64_t off = 0; off < fln[l]; off += DCH) {
        uint64_t m = fln[l] - off < DCH ? fln[l] - off : DCH;
        dread(flfd[l], rb, (size_t)m * RS, off * RS);
        for (uint64_t j = 0; j < m; j++) {
          const uint8_t *rec = rb + j * RS;
          if (dgen(rec) == DHOLE) continue;
          fputs("MS", ofp);
          opacked((const uint32_t *)(rec + DWO));
          fputc('\n', ofp);
        }
      }
    }
    for (int k = 0; k < NMAX; k++) {
      dmx_t *m = &dmx[k];
      if (!m->set) fprintf(ofp, "MX\t%d\t0\t0\n", k);
      else {
        fprintf(ofp, "MX\t%d\t1\t%lld", k, (long long)atomic_load(&m->v));
        opacked(m->w);
        fputc('\n', ofp);
      }
    }
  }
  uint64_t cnt = 0;
  for (int l = 0; l < nl; l++) {
    if (l > 0) { cnt += fln[l]; continue; }
    for (uint64_t off = 0; off < fln[0]; off += DCH) {
      uint64_t m = fln[0] - off < DCH ? fln[0] - off : DCH;
      dread(flfd[0], rb, (size_t)m * RS, off * RS);
      for (uint64_t j = 0; j < m; j++) if (dgen(rb + j * RS) != DHOLE) cnt++;
    }
  }
  double p = cnt ? orate / (double)cnt : 0;
  uint64_t r = (uint64_t)time(NULL) ^ ((uint64_t)getpid() << 32) ^ 0x9e3779b97f4a7c15ull;
  tl_flush_hook = NULL;
  for (int l = 0; l < nl; l++) {
    for (uint64_t off = 0; off < fln[l]; off += DCH) {
      uint64_t m = fln[l] - off < DCH ? fln[l] - off : DCH;
      dread(flfd[l], rb, (size_t)m * RS, off * RS);
      for (uint64_t j = 0; j < m; j++) {
        const uint8_t *rec = rb + j * RS;
        if (dgen(rec) == DHOLE) continue;
        r = mix64(r + 0x9e3779b97f4a7c15ull);
        if ((double)(r >> 11) * 0x1.0p-53 >= p) continue;
        V cur[2 * NS], s1[2 * NS];
        unpack((const uint32_t *)(rec + DWO), cur);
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
    }
  }
  free(rb);
}

#ifdef TLAC_WORK
#ifdef TLAC_WORK64
typedef int64_t work_w_t;
#else
typedef int32_t work_w_t;
#endif

typedef struct {
  work_w_t w;
  work_w_t c;
  uint32_t src;
  uint32_t dst;
  uint16_t act_id;
} work_edge_t;

typedef struct {
  work_edge_t *e;
  work_w_t *mw;
  work_w_t *aw;
  size_t n;
  size_t cap;
} __attribute__((aligned(64))) work_elog_t;

typedef struct {
  work_w_t w;
  work_w_t c;
  work_w_t mw;
  work_w_t aw;
  uint32_t dst;
  uint16_t act_id;
} work_ce_t;

#ifdef TLAC_WORK64
_Static_assert(sizeof(work_ce_t) == 40, "work_ce_t 64-bit size");
#else
_Static_assert(sizeof(work_ce_t) == 24, "work_ce_t 32-bit size");
#endif

typedef struct {
  uint64_t N;
  uint64_t E;
  uint64_t *head;
  work_ce_t *ce;
} work_graph_t;

static work_elog_t *work_elogs;
static int64_t (*work_prim_fn)(V *s0, V *s1);
static int work_need_mw;
static int work_need_aw;

static void work_init(int nt) {
  work_prim_fn = tl_work_spec.has_cycle ? tl_work_spec.cycle_work
               : tl_work_spec.has_macro ? tl_work_spec.macro_work
               : tl_work_spec.action_work;
  work_need_mw = tl_work_spec.has_macro && tl_work_spec.macro_work != work_prim_fn;
  work_need_aw = tl_work_spec.has_action && tl_work_spec.action_work != work_prim_fn &&
                 (!tl_work_spec.has_macro || tl_work_spec.action_work != tl_work_spec.macro_work);
  work_elogs = aligned_alloc(64, (size_t)nt * sizeof(work_elog_t));
  if (!work_elogs) { perror("aligned_alloc"); exit(75); }
  memset(work_elogs, 0, (size_t)nt * sizeof(work_elog_t));
}

static inline int64_t work_eval64(int64_t (*fn)(V *, V *), V *s0, V *s1) {
  int sp = tl_phase;
  const V *ss = tl_phstate;
  tl_phase = PH_WORK;
  tl_phstate = s1;
  int64_t r = fn(s0, s1);
  tl_phase = sp;
  tl_phstate = ss;
  return r;
}

static inline work_w_t work_narrow(int64_t v) {
#ifdef TLAC_WORK64
  return v;
#else
  if (__builtin_expect(v < INT32_MIN || v > INT32_MAX, 0))
    tl_fail(75 | TL_LOCAL, "work weight overflow (%lld); recompile with TLAC_WORK64=1", (long long)v);
  return (int32_t)v;
#endif
}

static void work_record_edge(uint32_t src, uint32_t dst, V *s0, V *s1, int act_id) {
  work_w_t w = work_prim_fn ? work_narrow(work_eval64(work_prim_fn, s0, s1)) : 0;
  int64_t c64 = (tl_work_spec.has_cycle && tl_work_spec.cycle_cost) ? work_eval64(tl_work_spec.cycle_cost, s0, s1) : 0;
  if (tl_work_spec.has_cycle && c64 < 0) tl_fail(75 | TL_LOCAL, "negative cycle cost (%lld)", (long long)c64);
  work_w_t c = (tl_work_spec.has_cycle && tl_work_spec.cycle_cost) ? work_narrow(c64) : 0;
  work_w_t mw = work_need_mw ? work_narrow(work_eval64(tl_work_spec.macro_work, s0, s1)) : 0;
  work_w_t aw = work_need_aw ? work_narrow(work_eval64(tl_work_spec.action_work, s0, s1)) : 0;
  work_elog_t *l = &work_elogs[tid];
  if (l->n == l->cap) {
    size_t nc = l->cap ? l->cap * 2 : 1024;
    l->e = realloc(l->e, nc * sizeof(work_edge_t));
    if (!l->e) { perror("realloc"); exit(75); }
    if (work_need_mw) {
      l->mw = realloc(l->mw, nc * sizeof(work_w_t));
      if (!l->mw) { perror("realloc"); exit(75); }
    }
    if (work_need_aw) {
      l->aw = realloc(l->aw, nc * sizeof(work_w_t));
      if (!l->aw) { perror("realloc"); exit(75); }
    }
    l->cap = nc;
  }
  uint16_t aid = (act_id >= 0 && act_id < 0xFFFF) ? (uint16_t)act_id : 0xFFFFu;
  l->e[l->n] = (work_edge_t){.w = w, .c = c, .src = src, .dst = dst, .act_id = aid};
  if (work_need_mw) l->mw[l->n] = mw;
  if (work_need_aw) l->aw[l->n] = aw;
  l->n++;
}

static int work_ce_cmp(const void *pa, const void *pb) {
  const work_ce_t *a = (const work_ce_t *)pa;
  const work_ce_t *b = (const work_ce_t *)pb;
  if (a->dst != b->dst) return a->dst < b->dst ? -1 : 1;
  if (a->act_id != b->act_id) return a->act_id < b->act_id ? -1 : 1;
  if (a->w != b->w) return a->w < b->w ? -1 : 1;
  if (a->c != b->c) return a->c < b->c ? -1 : 1;
  if (a->mw != b->mw) return a->mw < b->mw ? -1 : 1;
  if (a->aw != b->aw) return a->aw < b->aw ? -1 : 1;
  return 0;
}

static void work_build_graph(work_graph_t *G) {
  uint64_t N = atomic_load(&nalloc);
  uint64_t *deg = calloc((size_t)(N + 1), sizeof(uint64_t));
  if (!deg) { perror("calloc"); exit(75); }
  uint64_t E = 0;
  for (int t = 0; t < NT; t++) {
    work_elog_t *l = &work_elogs[t];
    E += l->n;
    for (size_t i = 0; i < l->n; i++) deg[l->e[i].src]++;
  }
  uint64_t *head = malloc((size_t)(N + 1) * sizeof(uint64_t));
  uint64_t *cur = malloc((size_t)(N + 1) * sizeof(uint64_t));
  work_ce_t *ce = malloc((size_t)(E ? E : 1) * sizeof(work_ce_t));
  if (!head || !cur || !ce) { perror("malloc"); exit(75); }
  uint64_t acc = 0;
  for (uint64_t u = 0; u < N; u++) {
    head[u] = acc;
    cur[u] = acc;
    acc += deg[u];
  }
  head[N] = acc;
  free(deg);
  int aw_from_mw = tl_work_spec.has_action && tl_work_spec.has_macro &&
                   !work_need_aw && tl_work_spec.action_work == tl_work_spec.macro_work && work_need_mw;
  for (int t = 0; t < NT; t++) {
    work_elog_t *l = &work_elogs[t];
    for (size_t i = 0; i < l->n; i++) {
      work_edge_t e = l->e[i];
      work_w_t mw = work_need_mw ? l->mw[i] : e.w;
      work_w_t aw = work_need_aw ? l->aw[i] : (aw_from_mw ? mw : e.w);
      uint64_t pos = cur[e.src]++;
      ce[pos] = (work_ce_t){.w = e.w, .c = e.c, .mw = mw, .aw = aw, .dst = e.dst, .act_id = e.act_id};
    }
    free(l->e);
    free(l->mw);
    free(l->aw);
  }
  free(work_elogs);
  work_elogs = NULL;
  free(cur);
  for (uint64_t u = 0; u < N; u++) {
    uint64_t s = head[u], n = head[u + 1] - s;
    if (n <= 1) continue;
    if (n <= 32) {
      for (uint64_t i = 1; i < n; i++) {
        work_ce_t x = ce[s + i];
        uint64_t j = i;
        while (j > 0 && work_ce_cmp(&ce[s + j - 1], &x) > 0) {
          ce[s + j] = ce[s + j - 1];
          j--;
        }
        ce[s + j] = x;
      }
    } else {
      qsort(ce + s, (size_t)n, sizeof(work_ce_t), work_ce_cmp);
    }
  }
  G->N = N;
  G->E = E;
  G->head = head;
  G->ce = ce;
}

static uint64_t work_stem_depth(uint32_t u) {
  uint64_t d = 0;
  for (uint32_t x = u; x != NONE; x = parent[x]) d++;
  return d;
}

static int work_print_stem(uint32_t target) {
  uint64_t len = work_stem_depth(target);
  uint32_t *chain = malloc((size_t)(len + 1) * sizeof(uint32_t));
  if (!chain) { perror("malloc"); exit(75); }
  uint64_t p = len;
  for (uint32_t x = target; x != NONE; x = parent[x]) chain[--p] = x;
  for (uint64_t i = 0; i < len; i++) {
    print_packed((int)(i + 1), states + (uint64_t)chain[i] * NW, i == 0);
  }
  free(chain);
  return (int)len;
}

static int work_print_lasso(const uint32_t *cyc, size_t len) {
  if (len == 0) return 0;
  size_t best_r = 0;
  uint64_t best_d = work_stem_depth(cyc[0]);
  for (size_t i = 1; i < len; i++) {
    uint64_t d = work_stem_depth(cyc[i]);
    if (d < best_d || (d == best_d && cyc[i] < cyc[best_r])) {
      best_d = d;
      best_r = i;
    }
  }
  int np0 = work_print_stem(cyc[best_r]);
  for (size_t i = 1; i < len; i++) {
    uint32_t s = cyc[(best_r + i) % len];
    print_packed(np0 + (int)i, states + (uint64_t)s * NW, 0);
  }
  printf("Back to state %d\n\n", np0);
  return np0 + (int)(len - 1);
}

static void work_fmt_double(char *buf, size_t cap, double v) {
  if (!isfinite(v)) {
    snprintf(buf, cap, "null");
    return;
  }
  if (v == 0.0) {
    snprintf(buf, cap, "0.0");
    return;
  }
  int n = snprintf(buf, cap, "%.17g", v);
  if (n > 0 && (size_t)n + 2 < cap && !strchr(buf, '.') && !strchr(buf, 'e') && !strchr(buf, 'E')) {
    buf[n] = '.';
    buf[n + 1] = '0';
    buf[n + 2] = '\0';
  }
}

static void work_emit_cycle_json(const char *verdict, int64_t w, int64_t c, int has_ratio,
                                 double ratio, size_t cyc_len, int trace_states, int truncated) {
  char rbuf[64];
  if (!has_ratio) snprintf(rbuf, sizeof rbuf, "null");
  else work_fmt_double(rbuf, sizeof rbuf, ratio);
  printf("TLAC_WORK_JSON: {\"kind\":\"cycle\",\"verdict\":\"%s\",\"work\":%lld,\"cost\":%lld,\"ratio\":%s,\"cycle_len\":%zu,\"states\":%llu,\"trace_states\":%d,\"lower_bound\":%s}\n",
         verdict, (long long)w, (long long)c, rbuf, cyc_len,
         (unsigned long long)distinct(), trace_states, truncated ? "true" : "false");
}

static void work_emit_macro_json(const char *verdict, int64_t w, uint32_t steps,
                                 size_t cyc_len, int trace_states, int truncated) {
  printf("TLAC_WORK_JSON: {\"kind\":\"macro\",\"verdict\":\"%s\",\"work\":%lld,\"steps\":%u,\"cycle_len\":%zu,\"states\":%llu,\"trace_states\":%d,\"lower_bound\":%s}\n",
         verdict, (long long)w, steps, cyc_len,
         (unsigned long long)distinct(), trace_states, truncated ? "true" : "false");
}

typedef struct {
  uint32_t *comp;
  uint32_t *verts;
  uint32_t *off;
  uint32_t nscc;
} work_scc_t;

static void work_tarjan_scc(const work_graph_t *G, const uint8_t *active, work_scc_t *S) {
  uint64_t N = G->N;
  uint32_t *idx = calloc((size_t)(N + 1), sizeof(uint32_t));
  uint32_t *stk = malloc((size_t)(N + 1) * sizeof(uint32_t));
  uint32_t *comp = malloc((size_t)(N + 1) * sizeof(uint32_t));
  uint32_t *verts = malloc((size_t)(N + 1) * sizeof(uint32_t));
  uint32_t *off = malloc((size_t)(N + 2) * sizeof(uint32_t));
  gframe_t *cs = malloc((size_t)(N + 1) * sizeof(gframe_t));
  if (!idx || !stk || !comp || !verts || !off || !cs) { perror("malloc"); exit(75); }
  memset(comp, 0xFF, (size_t)(N + 1) * sizeof(uint32_t));
  uint32_t cnt = 0, top = 0, ncomp = 0, vn = 0;
  for (uint64_t r = 0; r < N; r++) {
    if (parent[r] == HOLE) continue;
    if (active && !active[r]) continue;
    if (idx[r]) continue;
    uint32_t csp = 0;
    idx[r] = ++cnt;
    stk[top++] = (uint32_t)r;
    cs[csp++] = (gframe_t){(uint32_t)r, cnt, G->head[r]};
    while (csp) {
      uint32_t v = cs[csp - 1].v;
      uint64_t end = G->head[v + 1];
      if (cs[csp - 1].pos < end) {
        uint32_t w = G->ce[cs[csp - 1].pos++].dst;
        if (parent[w] == HOLE) continue;
        if (active && !active[w]) continue;
        if (!idx[w]) {
          idx[w] = ++cnt;
          stk[top++] = w;
          cs[csp++] = (gframe_t){w, cnt, G->head[w]};
        } else if (comp[w] == NONE && idx[w] < cs[csp - 1].low) {
          cs[csp - 1].low = idx[w];
        }
        continue;
      }
      uint32_t vlow = cs[--csp].low;
      if (csp && vlow < cs[csp - 1].low) cs[csp - 1].low = vlow;
      if (vlow != idx[v]) continue;
      uint32_t cid = ncomp++;
      off[cid] = vn;
      uint32_t u;
      do {
        u = stk[--top];
        comp[u] = cid;
        verts[vn++] = u;
      } while (u != v);
    }
  }
  off[ncomp] = vn;
  free(idx);
  free(stk);
  free(cs);
  S->comp = comp;
  S->verts = verts;
  S->off = off;
  S->nscc = ncomp;
}

static int work_scc_nontrivial(const work_graph_t *G, const work_scc_t *S, uint32_t cid) {
  uint32_t a = S->off[cid], b = S->off[cid + 1];
  if (b - a >= 2) return 1;
  if (b - a == 0) return 0;
  uint32_t u = S->verts[a];
  for (uint64_t e = G->head[u]; e < G->head[u + 1]; e++) {
    if (G->ce[e].dst == u) return 1;
  }
  return 0;
}

static int64_t work_gcd64(int64_t a, int64_t b) {
  uint64_t x = a < 0 ? (uint64_t)(-(a + 1)) + 1ull : (uint64_t)a;
  uint64_t y = b < 0 ? (uint64_t)(-(b + 1)) + 1ull : (uint64_t)b;
  while (y) { uint64_t t = x % y; x = y; y = t; }
  return x ? (int64_t)x : 1;
}

static int work_spfa_pos_cycle(const work_graph_t *G, const uint32_t *verts, uint32_t n,
                               const uint32_t *comp, uint32_t cid, const uint32_t *loc,
                               int mode, int64_t P, int64_t Q,
                               uint32_t **out_cyc, size_t *out_len, int64_t *out_w, int64_t *out_c) {
  int found_self = 0;
  __int128 best_self_wt = 0;
  uint32_t best_self_u = 0;
  uint64_t best_self_e = 0;
  for (uint32_t lu = 0; lu < n; lu++) {
    uint32_t u = verts[lu];
    for (uint64_t ei = G->head[u]; ei < G->head[u + 1]; ei++) {
      const work_ce_t *ce = &G->ce[ei];
      if (ce->dst != u) continue;
      if ((mode == 0 || mode == 3) && ce->c > 0) continue;
      __int128 wt = mode == 0 ? (__int128)ce->w
                  : mode == 1 ? ((__int128)Q * ce->w - (__int128)P * ce->c)
                  : mode == 3 ? ((__int128)Q * ce->w - (__int128)P)
                  : (__int128)ce->mw;
      if (wt > 0 && (!found_self || wt > best_self_wt)) {
        found_self = 1;
        best_self_wt = wt;
        best_self_u = u;
        best_self_e = ei;
      }
    }
  }
  if (found_self) {
    uint32_t *cyc = malloc(sizeof(uint32_t));
    if (!cyc) { perror("malloc"); exit(75); }
    cyc[0] = best_self_u;
    *out_cyc = cyc;
    *out_len = 1;
    *out_w = mode == 2 ? (int64_t)G->ce[best_self_e].mw : (int64_t)G->ce[best_self_e].w;
    *out_c = mode == 2 ? 0 : (int64_t)G->ce[best_self_e].c;
    return 1;
  }

  __int128 *dist = calloc(n, sizeof(__int128));
  int32_t *pred_v = malloc((size_t)n * sizeof(int32_t));
  uint64_t *pred_e = malloc((size_t)n * sizeof(uint64_t));
  uint32_t *plen = calloc(n, sizeof(uint32_t));
  uint32_t *q = malloc((size_t)n * sizeof(uint32_t));
  uint8_t *in_q = malloc(n);
  uint32_t *seen = calloc(n, sizeof(uint32_t));
  if (!dist || !pred_v || !pred_e || !plen || !q || !in_q || !seen) { perror("malloc"); exit(75); }
  for (uint32_t i = 0; i < n; i++) { pred_v[i] = -1; q[i] = i; in_q[i] = 1; }
  uint32_t qh = 0, qt = 0, qcnt = n, stamp = 0;
  uint64_t relax_cnt = 0;
  int found = 0;
  uint32_t cyc_start = 0;

  while (qcnt > 0 && !found) {
    uint32_t lu = q[qh];
    qh++;
    if (qh == n) qh = 0;
    qcnt--;
    in_q[lu] = 0;
    uint32_t u = verts[lu];
    for (uint64_t ei = G->head[u]; ei < G->head[u + 1]; ei++) {
      const work_ce_t *ce = &G->ce[ei];
      uint32_t v = ce->dst;
      if (comp[v] != cid) continue;
      if ((mode == 0 || mode == 3) && ce->c > 0) continue;
      __int128 wt = mode == 0 ? (__int128)ce->w
                  : mode == 1 ? ((__int128)Q * ce->w - (__int128)P * ce->c)
                  : mode == 3 ? ((__int128)Q * ce->w - (__int128)P)
                  : (__int128)ce->mw;
      uint32_t lv = loc[v];
      __int128 nd = dist[lu] + wt;
      if (nd > dist[lv]) {
        dist[lv] = nd;
        pred_v[lv] = (int32_t)lu;
        pred_e[lv] = ei;
        plen[lv] = plen[lu] + 1;
        relax_cnt++;
        if (plen[lv] >= n || (relax_cnt & 1023u) == 0) {
          stamp++;
          if (stamp == 0) { memset(seen, 0, (size_t)n * sizeof(uint32_t)); stamp = 1; }
          int32_t cur = (int32_t)lv;
          while (cur >= 0) {
            if (seen[cur] == stamp) {
              found = 1;
              cyc_start = (uint32_t)cur;
              break;
            }
            seen[cur] = stamp;
            cur = pred_v[cur];
          }
          if (found) break;
        }
        if (!in_q[lv]) {
          in_q[lv] = 1;
          q[qt] = lv;
          qt++;
          if (qt == n) qt = 0;
          qcnt++;
        }
      }
    }
  }

  if (found) {
    uint32_t *rev_v = malloc((size_t)n * sizeof(uint32_t));
    uint64_t *rev_e = malloc((size_t)n * sizeof(uint64_t));
    if (!rev_v || !rev_e) { perror("malloc"); exit(75); }
    size_t len = 0;
    uint32_t cur = cyc_start;
    do {
      rev_v[len] = cur;
      rev_e[len] = pred_e[cur];
      len++;
      cur = (uint32_t)pred_v[cur];
    } while (cur != cyc_start);
    uint32_t *cyc = malloc(len * sizeof(uint32_t));
    if (!cyc) { perror("malloc"); exit(75); }
    int64_t sw = 0, sc = 0;
    for (size_t i = 0; i < len; i++) {
      cyc[i] = verts[rev_v[len - 1 - i]];
      uint64_t ei = rev_e[(len - 2 - i + len) % len];
      sw += mode == 2 ? (int64_t)G->ce[ei].mw : (int64_t)G->ce[ei].w;
      sc += mode == 2 ? 0 : (int64_t)G->ce[ei].c;
    }
    free(rev_v);
    free(rev_e);
    *out_cyc = cyc;
    *out_len = len;
    *out_w = sw;
    *out_c = sc;
  }

  free(dist);
  free(pred_v);
  free(pred_e);
  free(plen);
  free(q);
  free(in_q);
  free(seen);
  return found;
}

static int work_find_seed_cycle(const work_graph_t *G, const uint32_t *verts, uint32_t n,
                                const uint32_t *comp, uint32_t cid, const uint32_t *loc,
                                int require_pos_cost,
                                uint32_t **out_cyc, size_t *out_len, int64_t *out_w, int64_t *out_c) {
  uint32_t seed_lu = NONE, seed_lv = NONE;
  uint64_t seed_ei = 0;
  for (uint32_t lu = 0; lu < n && seed_lu == NONE; lu++) {
    uint32_t u = verts[lu];
    for (uint64_t ei = G->head[u]; ei < G->head[u + 1]; ei++) {
      const work_ce_t *ce = &G->ce[ei];
      if (comp[ce->dst] != cid) continue;
      if (require_pos_cost && ce->c <= 0) continue;
      seed_lu = lu;
      seed_lv = loc[ce->dst];
      seed_ei = ei;
      break;
    }
  }
  if (seed_lu == NONE) return 0;
  if (seed_lu == seed_lv) {
    uint32_t *cyc = malloc(sizeof(uint32_t));
    if (!cyc) { perror("malloc"); exit(75); }
    cyc[0] = verts[seed_lu];
    *out_cyc = cyc;
    *out_len = 1;
    *out_w = G->ce[seed_ei].w;
    *out_c = G->ce[seed_ei].c;
    return 1;
  }
  int32_t *pv = malloc((size_t)n * sizeof(int32_t));
  uint64_t *pe = malloc((size_t)n * sizeof(uint64_t));
  uint32_t *q = malloc((size_t)n * sizeof(uint32_t));
  uint8_t *vis = calloc(n, 1);
  if (!pv || !pe || !q || !vis) { perror("malloc"); exit(75); }
  uint32_t qh = 0, qt = 0;
  vis[seed_lv] = 1;
  pv[seed_lv] = -1;
  q[qt++] = seed_lv;
  int hit = 0;
  while (qh < qt && !hit) {
    uint32_t lu = q[qh++];
    uint32_t u = verts[lu];
    for (uint64_t ei = G->head[u]; ei < G->head[u + 1]; ei++) {
      uint32_t v = G->ce[ei].dst;
      if (comp[v] != cid) continue;
      uint32_t lv = loc[v];
      if (vis[lv]) continue;
      vis[lv] = 1;
      pv[lv] = (int32_t)lu;
      pe[lv] = ei;
      if (lv == seed_lu) { hit = 1; break; }
      q[qt++] = lv;
    }
  }
  if (hit) {
    size_t plen = 1;
    for (uint32_t cur = seed_lu; cur != seed_lv; cur = (uint32_t)pv[cur]) plen++;
    uint32_t *cyc = malloc(plen * sizeof(uint32_t));
    if (!cyc) { perror("malloc"); exit(75); }
    int64_t sw = G->ce[seed_ei].w;
    int64_t sc = G->ce[seed_ei].c;
    size_t p = plen;
    cyc[--p] = verts[seed_lu];
    for (uint32_t cur = seed_lu; cur != seed_lv; cur = (uint32_t)pv[cur]) {
      sw += G->ce[pe[cur]].w;
      sc += G->ce[pe[cur]].c;
      cyc[--p] = verts[pv[cur]];
    }
    *out_cyc = cyc;
    *out_len = plen;
    *out_w = sw;
    *out_c = sc;
  }
  free(pv);
  free(pe);
  free(q);
  free(vis);
  return hit;
}

static void work_run_cycle(const work_graph_t *G, int truncated) {
  const char *lb = truncated ? " (lower bound)" : "";
  work_scc_t S;
  work_tarjan_scc(G, NULL, &S);
  uint32_t *loc = malloc((size_t)(G->N + 1) * sizeof(uint32_t));
  if (!loc) { perror("malloc"); exit(75); }
  int any_cycle = 0;
  int have_unbounded = 0;
  int64_t ub_w = 0, ub_c = 0;
  uint32_t *ub_cyc = NULL;
  size_t ub_len = 0;
  for (uint32_t cid = 0; cid < S.nscc; cid++) {
    if (!work_scc_nontrivial(G, &S, cid)) continue;
    any_cycle = 1;
    uint32_t a = S.off[cid], n = S.off[cid + 1] - a;
    const uint32_t *verts = S.verts + a;
    for (uint32_t i = 0; i < n; i++) loc[verts[i]] = i;
    if (!have_unbounded) {
      uint32_t *cyc = NULL;
      size_t clen = 0;
      int64_t cw = 0, cc = 0;
      if (!work_spfa_pos_cycle(G, verts, n, S.comp, cid, loc, 0, 0, 1, &cyc, &clen, &cw, &cc)) continue;
      have_unbounded = 1;
      ub_w = cw;
      ub_c = cc;
      ub_cyc = cyc;
      ub_len = clen;
    }
    for (;;) {
      int64_t g = work_gcd64(ub_w, (int64_t)ub_len);
      int64_t P = ub_w / g;
      int64_t Q = (int64_t)ub_len / g;
      uint32_t *ncyc = NULL;
      size_t nlen = 0;
      int64_t nw = 0, nc = 0;
      if (!work_spfa_pos_cycle(G, verts, n, S.comp, cid, loc, 3, P, Q, &ncyc, &nlen, &nw, &nc)) break;
      free(ub_cyc);
      ub_w = nw;
      ub_c = nc;
      ub_cyc = ncyc;
      ub_len = nlen;
    }
  }
  if (have_unbounded) {
    printf("TLAC_WORK_CYCLE: UNBOUNDED (zero-cost positive cycle, w=%lld, c=%lld, len=%zu)%s\n",
           (long long)ub_w, (long long)ub_c, ub_len, lb);
    int ts = work_print_lasso(ub_cyc, ub_len);
    work_emit_cycle_json("UNBOUNDED", ub_w, ub_c, 0, 0.0, ub_len, ts, truncated);
    free(ub_cyc);
    free(loc);
    free(S.comp);
    free(S.verts);
    free(S.off);
    return;
  }
  if (!any_cycle) {
    printf("TLAC_WORK_CYCLE: ACYCLIC%s\n", lb);
    work_emit_cycle_json("ZERO", 0, 0, 1, 0.0, 0, 0, truncated);
    free(loc);
    free(S.comp);
    free(S.verts);
    free(S.off);
    return;
  }

  int have_best = 0;
  int64_t best_w = 0, best_c = 1;
  uint32_t *best_cyc = NULL;
  size_t best_len = 0;

  int have_zcyc = 0;
  int64_t z_w = 0, z_c = 0;
  uint32_t *z_cyc = NULL;
  size_t z_len = 0;

  for (uint32_t cid = 0; cid < S.nscc; cid++) {
    if (!work_scc_nontrivial(G, &S, cid)) continue;
    uint32_t a = S.off[cid], n = S.off[cid + 1] - a;
    const uint32_t *verts = S.verts + a;
    for (uint32_t i = 0; i < n; i++) loc[verts[i]] = i;

    if (!have_best) {
      uint32_t *scyc = NULL;
      size_t slen = 0;
      int64_t sw = 0, sc = 0;
      if (work_find_seed_cycle(G, verts, n, S.comp, cid, loc, 1, &scyc, &slen, &sw, &sc)) {
        have_best = 1;
        best_w = sw;
        best_c = sc;
        best_cyc = scyc;
        best_len = slen;
      } else if (!have_zcyc && work_find_seed_cycle(G, verts, n, S.comp, cid, loc, 0, &scyc, &slen, &sw, &sc)) {
        have_zcyc = 1;
        z_w = sw;
        z_c = sc;
        z_cyc = scyc;
        z_len = slen;
      }
    }
    if (!have_best) continue;

    for (;;) {
      int64_t g = work_gcd64(best_w, best_c);
      int64_t P = best_w / g;
      int64_t Q = best_c / g;
      uint32_t *ncyc = NULL;
      size_t nlen = 0;
      int64_t nw = 0, nc = 0;
      if (!work_spfa_pos_cycle(G, verts, n, S.comp, cid, loc, 1, P, Q, &ncyc, &nlen, &nw, &nc)) break;
      if (nc <= 0 && nw > 0) {
        printf("TLAC_WORK_CYCLE: UNBOUNDED (zero-cost positive cycle, w=%lld, c=%lld, len=%zu)%s\n",
               (long long)nw, (long long)nc, nlen, lb);
        int ts = work_print_lasso(ncyc, nlen);
        work_emit_cycle_json("UNBOUNDED", nw, nc, 0, 0.0, nlen, ts, truncated);
        free(ncyc);
        free(best_cyc);
        free(z_cyc);
        free(loc);
        free(S.comp);
        free(S.verts);
        free(S.off);
        return;
      }
      free(best_cyc);
      best_w = nw;
      best_c = nc;
      best_cyc = ncyc;
      best_len = nlen;
    }
  }

  if (have_best) {
    double ratio = (double)best_w / (double)best_c;
    printf("TLAC_WORK_CYCLE: %.6f (w=%lld, c=%lld, len=%zu)%s\n",
           ratio, (long long)best_w, (long long)best_c, best_len, lb);
    int ts = work_print_lasso(best_cyc, best_len);
    if (best_w == 0 || ratio == 0.0) {
      work_emit_cycle_json("ZERO", best_w, best_c, 1, 0.0, best_len, ts, truncated);
    } else {
      work_emit_cycle_json("BOUNDED", best_w, best_c, 1, ratio, best_len, ts, truncated);
    }
  } else if (have_zcyc) {
    printf("TLAC_WORK_CYCLE: 0.000000 (w=%lld, c=%lld, len=%zu)%s\n",
           (long long)z_w, (long long)z_c, z_len, lb);
    int ts = work_print_lasso(z_cyc, z_len);
    work_emit_cycle_json("ZERO", z_w, z_c, 1, 0.0, z_len, ts, truncated);
  } else {
    printf("TLAC_WORK_CYCLE: ACYCLIC%s\n", lb);
    work_emit_cycle_json("ZERO", 0, 0, 1, 0.0, 0, 0, truncated);
  }

  free(best_cyc);
  free(z_cyc);
  free(loc);
  free(S.comp);
  free(S.verts);
  free(S.off);
}

static void work_run_macro(const work_graph_t *G, int truncated) {
  const char *lb = truncated ? " (lower bound)" : "";
  uint64_t N = G->N;
  uint8_t *is_idle = calloc((size_t)(N + 1), 1);
  uint8_t *non_idle = calloc((size_t)(N + 1), 1);
  if (!is_idle || !non_idle) { perror("calloc"); exit(75); }
  V st[2 * NS];
  tl_transient_begin();
  for (uint64_t u = 0; u < N; u++) {
    if (parent[u] == HOLE) continue;
    uint64_t m = TL_MARK();
    memset(st, 0xFF, sizeof st);
    unpack(states + u * NW, st);
    int idl = tl_work_spec.macro_idle(st) ? 1 : 0;
    TL_REL0(m);
    is_idle[u] = (uint8_t)idl;
    non_idle[u] = (uint8_t)(!idl);
  }

  work_scc_t S;
  work_tarjan_scc(G, non_idle, &S);
  uint32_t *loc = malloc((size_t)(N + 1) * sizeof(uint32_t));
  if (!loc) { perror("malloc"); exit(75); }
  for (uint32_t cid = 0; cid < S.nscc; cid++) {
    if (!work_scc_nontrivial(G, &S, cid)) continue;
    uint32_t a = S.off[cid], n = S.off[cid + 1] - a;
    const uint32_t *verts = S.verts + a;
    for (uint32_t i = 0; i < n; i++) loc[verts[i]] = i;
    uint32_t *cyc = NULL;
    size_t clen = 0;
    int64_t cw = 0, cc = 0;
    if (work_spfa_pos_cycle(G, verts, n, S.comp, cid, loc, 2, 0, 1, &cyc, &clen, &cw, &cc)) {
      printf("TLAC_WORK_MACRO: UNBOUNDED (non-idle positive cycle, w=%lld, len=%zu)%s\n",
             (long long)cw, clen, lb);
      int ts = work_print_lasso(cyc, clen);
      work_emit_macro_json("UNBOUNDED", cw, 0, clen, ts, truncated);
      free(cyc);
      free(loc);
      free(S.comp);
      free(S.verts);
      free(S.off);
      free(is_idle);
      free(non_idle);
      return;
    }
  }
  free(loc);
  free(S.comp);
  free(S.verts);
  free(S.off);

  int64_t *best_w = malloc((size_t)(N + 1) * sizeof(int64_t));
  uint32_t *best_steps = calloc((size_t)(N + 1), sizeof(uint32_t));
  uint32_t *best_prev = malloc((size_t)(N + 1) * sizeof(uint32_t));
  uint32_t *q = malloc((size_t)(N + 1) * sizeof(uint32_t));
  uint8_t *in_q = calloc((size_t)(N + 1), 1);
  if (!best_w || !best_steps || !best_prev || !q || !in_q) { perror("malloc"); exit(75); }
  const int64_t NEG_INF = INT64_MIN / 4;
  for (uint64_t u = 0; u < N; u++) { best_w[u] = NEG_INF; best_prev[u] = NONE; }

  int found = 0;
  int64_t ans_w = NEG_INF;
  uint32_t ans_steps = 0, ans_u = NONE, ans_v = NONE;
  uint64_t qh = 0, qt = 0, qcnt = 0;

  for (uint64_t u = 0; u < N; u++) {
    if (parent[u] == HOLE || !is_idle[u]) continue;
    for (uint64_t ei = G->head[u]; ei < G->head[u + 1]; ei++) {
      const work_ce_t *ce = &G->ce[ei];
      uint32_t v = ce->dst;
      if (parent[v] == HOLE) continue;
      int64_t w = ce->mw;
      if (is_idle[v]) {
        if (!found || w > ans_w) {
          found = 1;
          ans_w = w;
          ans_steps = 1;
          ans_u = (uint32_t)u;
          ans_v = v;
        }
      } else {
        if (w > best_w[v]) {
          best_w[v] = w;
          best_steps[v] = 1;
          best_prev[v] = (uint32_t)u;
          if (!in_q[v]) {
            in_q[v] = 1;
            q[qt++] = v;
            if (qt == N) qt = 0;
            qcnt++;
          }
        }
      }
    }
  }

  while (qcnt > 0) {
    uint32_t u = q[qh++];
    if (qh == N) qh = 0;
    qcnt--;
    in_q[u] = 0;
    for (uint64_t ei = G->head[u]; ei < G->head[u + 1]; ei++) {
      const work_ce_t *ce = &G->ce[ei];
      uint32_t v = ce->dst;
      if (parent[v] == HOLE) continue;
      int64_t nw = best_w[u] + (int64_t)ce->mw;
      uint32_t ns = best_steps[u] + 1;
      if (is_idle[v]) {
        if (!found || nw > ans_w) {
          found = 1;
          ans_w = nw;
          ans_steps = ns;
          ans_u = u;
          ans_v = v;
        }
      } else {
        if (nw > best_w[v]) {
          best_w[v] = nw;
          best_steps[v] = ns;
          best_prev[v] = u;
          if (!in_q[v]) {
            in_q[v] = 1;
            q[qt++] = v;
            if (qt == N) qt = 0;
            qcnt++;
          }
        }
      }
    }
  }

  if (!found) {
    printf("TLAC_WORK_MACRO: NONE%s\n", lb);
    work_emit_macro_json("NONE", 0, 0, 0, 0, truncated);
  } else {
    uint32_t *path = malloc((size_t)(ans_steps + 2) * sizeof(uint32_t));
    if (!path) { perror("malloc"); exit(75); }
    size_t idx = ans_steps;
    path[idx] = ans_v;
    uint32_t cur = ans_u;
    while (idx > 0) {
      path[--idx] = cur;
      if (idx == 0) break;
      cur = best_prev[cur];
    }
    printf("TLAC_WORK_MACRO: %lld (steps=%u)%s\n", (long long)ans_w, ans_steps, lb);
    int m = work_print_stem(path[0]);
    for (uint32_t i = 1; i <= ans_steps; i++) {
      print_packed(m + (int)i, states + (uint64_t)path[i] * NW, 0);
    }
    work_emit_macro_json(ans_w == 0 ? "ZERO" : "BOUNDED", ans_w, ans_steps, 0, m + (int)ans_steps, truncated);
    free(path);
  }

  free(best_w);
  free(best_steps);
  free(best_prev);
  free(q);
  free(in_q);
  free(is_idle);
  free(non_idle);
}

static void work_run_action(const work_graph_t *G, int truncated) {
  const char *lb = truncated ? " (lower bound)" : "";
  const char *at = getenv("TLAC_WORK_ACTION_TRACES");
  int want_traces = at && *at && strcmp(at, "0") != 0;
  uint64_t N = G->N;
  uint64_t E = G->E;
  int na = tl_spec.nactops;
  int K = tl_work_spec.burst_k > 0 ? tl_work_spec.burst_k : 6;
  uint64_t *acnt = calloc((size_t)(na + 1), sizeof(uint64_t));
  __int128 *asum = calloc((size_t)(na + 1), sizeof(__int128));
  int64_t *amax = malloc((size_t)(na + 1) * sizeof(int64_t));
  uint32_t *abest_src = calloc((size_t)(na + 1), sizeof(uint32_t));
  uint32_t *abest_dst = calloc((size_t)(na + 1), sizeof(uint32_t));
  uint64_t *abest_depth = malloc((size_t)(na + 1) * sizeof(uint64_t));
  uint8_t *ahave = calloc((size_t)(na + 1), 1);
  if (!acnt || !asum || !amax || !abest_src || !abest_dst || !abest_depth || !ahave) { perror("calloc"); exit(75); }
  for (int i = 0; i <= na; i++) { amax[i] = INT64_MIN; abest_depth[i] = UINT64_MAX; }

  __int128 tot_sum = 0;
  int64_t max_w = 0;
  int have_edge = 0;
  uint32_t best_src = 0, best_dst = 0;
  uint64_t best_depth = UINT64_MAX;

  for (uint64_t u = 0; u < N; u++) {
    if (parent[u] == HOLE) continue;
    for (uint64_t ei = G->head[u]; ei < G->head[u + 1]; ei++) {
      const work_ce_t *ce = &G->ce[ei];
      int64_t w = ce->aw;
      tot_sum += w;
      if (!have_edge || w > max_w) {
        have_edge = 1;
        max_w = w;
        best_src = (uint32_t)u;
        best_dst = ce->dst;
        best_depth = work_stem_depth((uint32_t)u);
      } else if (w == max_w && best_depth > 1) {
        uint64_t d = work_stem_depth((uint32_t)u);
        if (d < best_depth) {
          best_src = (uint32_t)u;
          best_dst = ce->dst;
          best_depth = d;
        }
      }
      int a = (ce->act_id < (uint16_t)na) ? (int)ce->act_id : na;
      acnt[a]++;
      asum[a] += w;
      if (!ahave[a] || w > amax[a]) {
        ahave[a] = 1;
        amax[a] = w;
        abest_src[a] = (uint32_t)u;
        abest_dst[a] = ce->dst;
        abest_depth[a] = want_traces ? work_stem_depth((uint32_t)u) : UINT64_MAX;
      } else if (want_traces && w == amax[a] && abest_depth[a] > 1) {
        uint64_t d = work_stem_depth((uint32_t)u);
        if (d < abest_depth[a]) {
          abest_src[a] = (uint32_t)u;
          abest_dst[a] = ce->dst;
          abest_depth[a] = d;
        }
      }
    }
  }

  int64_t burst = 0;
  if (E > 0) {
    int64_t *dp0 = calloc((size_t)(N + 1), sizeof(int64_t));
    int64_t *dp1 = calloc((size_t)(N + 1), sizeof(int64_t));
    if (!dp0 || !dp1) { perror("calloc"); exit(75); }
    for (int step = 1; step < K; step++) {
      for (uint64_t u = 0; u < N; u++) {
        if (parent[u] == HOLE) { dp1[u] = 0; continue; }
        int64_t best = 0;
        for (uint64_t ei = G->head[u]; ei < G->head[u + 1]; ei++) {
          int64_t v = (int64_t)G->ce[ei].aw + dp0[G->ce[ei].dst];
          if (v > best) best = v;
        }
        dp1[u] = best;
      }
      int64_t *tmp = dp0; dp0 = dp1; dp1 = tmp;
    }
    burst = INT64_MIN;
    for (uint64_t u = 0; u < N; u++) {
      if (parent[u] == HOLE) continue;
      for (uint64_t ei = G->head[u]; ei < G->head[u + 1]; ei++) {
        int64_t v = (int64_t)G->ce[ei].aw + dp0[G->ce[ei].dst];
        if (v > burst) burst = v;
      }
    }
    free(dp0);
    free(dp1);
  }

  double mean = E ? (double)tot_sum / (double)E : 0.0;
  printf("TLAC_WORK_SUMMARY: max=%lld mean=%.6f burst(%d)=%lld states=%llu edges=%llu%s\n",
         (long long)max_w, mean, K, (long long)burst,
         (unsigned long long)distinct(), (unsigned long long)E, lb);
  for (int a = 0; a < na; a++) {
    const char *nm = (tl_spec.actopnames && tl_spec.actopnames[a]) ? tl_spec.actopnames[a] : "?";
    if (acnt[a] > 0) {
      printf("TLAC_WORK_ACTION %s: max=%lld mean=%.6f count=%llu%s\n",
             nm, (long long)amax[a], (double)asum[a] / (double)acnt[a], (unsigned long long)acnt[a], lb);
    } else {
      printf("TLAC_WORK_ACTION %s: max=0 mean=0.000000 count=0%s\n", nm, lb);
    }
  }
  if (acnt[na] > 0) {
    printf("TLAC_WORK_ACTION Next: max=%lld mean=%.6f count=%llu%s\n",
           (long long)amax[na], (double)asum[na] / (double)acnt[na], (unsigned long long)acnt[na], lb);
  }
  if (have_edge) {
    int m = work_print_stem(best_src);
    print_packed(m + 1, states + (uint64_t)best_dst * NW, 0);
  }
  if (want_traces) {
    for (int a = 0; a <= na; a++) {
      if (!ahave[a]) continue;
      const char *nm = a < na ? ((tl_spec.actopnames && tl_spec.actopnames[a]) ? tl_spec.actopnames[a] : "?") : "Next";
      printf("TLAC_WORK_ACTION_TRACE_BEGIN %s max=%lld\n", nm, (long long)amax[a]);
      int m = work_print_stem(abest_src[a]);
      print_packed(m + 1, states + (uint64_t)abest_dst[a] * NW, 0);
      printf("TLAC_WORK_ACTION_TRACE_END %s\n", nm);
    }
  }
  char mbuf[64];
  work_fmt_double(mbuf, sizeof mbuf, mean);
  printf("TLAC_WORK_JSON: {\"kind\":\"action\",\"max\":%lld,\"mean\":%s,\"burst_k\":%d,\"burst\":%lld,\"states\":%llu,\"edges\":%llu,\"lower_bound\":%s}\n",
         (long long)max_w, mbuf, K, (long long)burst,
         (unsigned long long)distinct(), (unsigned long long)E, truncated ? "true" : "false");

  free(acnt);
  free(asum);
  free(amax);
  free(abest_src);
  free(abest_dst);
  free(abest_depth);
  free(ahave);
}

static void work_analyze(int truncated) {
  work_graph_t G;
  work_build_graph(&G);
  if (tl_work_spec.has_cycle) work_run_cycle(&G, truncated);
  if (tl_work_spec.has_macro) work_run_macro(&G, truncated);
  if (tl_work_spec.has_action) work_run_action(&G, truncated);
  free(G.head);
  free(G.ce);
}
#endif

int main(void) {
  signal(SIGPIPE, SIG_IGN);
  clock_gettime(CLOCK_MONOTONIC, &t0);
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  {
    const char *fpe = getenv("TLAC_FP");
    FP_MODE = fpe && *fpe && strcmp(fpe, "0") != 0;
    const char *fpnt = getenv("TLAC_FP_NOTRACE");
    fp_notrace = fpnt && *fpnt && strcmp(fpnt, "0") != 0;
    if (FP_MODE) {
      const char *dd0 = getenv("TLAC_DISK");
      if (dd0 && *dd0) { printf("TLAC_FP refused: TLAC_DISK and TLAC_FP cannot be combined\n"); fflush(stdout); _exit(4); }
#ifdef TLAC_WORK
      printf("TLAC_FP refused: TLAC_WORK needs the in-memory state table\n"); fflush(stdout); _exit(4);
#endif
#ifdef TLAC_DUMP_DOT
      { const char *de = getenv("TLAC_DUMP_DOT"); if (de && *de) { printf("TLAC_FP refused: TLAC_DUMP_DOT needs the in-memory state table\n"); fflush(stdout); _exit(4); } }
#endif
      { const char *oe = getenv("TLAC_ORACLE"); if (oe && *oe) { printf("TLAC_FP refused: TLAC_ORACLE needs the in-memory state table\n"); fflush(stdout); _exit(4); } }
      if (LIVE) { printf("TLAC_FP refused: temporal properties need the in-memory state table\n"); fflush(stdout); _exit(4); }
      if (tl_spec.view) { printf("TLAC_FP refused: VIEW needs the in-memory state table\n"); fflush(stdout); _exit(4); }
    }
  }
  const char *e = getenv("TLAC_THREADS");
  NT = e && atoi(e) > 0 ? atoi(e) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (NT < 1) NT = 1;
  tstat = aligned_alloc(64, (size_t)NT * sizeof(tstat_t));
  memset(tstat, 0, (size_t)NT * sizeof(tstat_t));
#ifdef TLAC_STATS
  act_stats_init(NT);
#endif
#ifdef TLAC_WORK
  work_init(NT);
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
  if (!FP_MODE) {
    states = reserve((size_t)1 << 39);
    parent = reserve((size_t)1 << 34);
    if (tl_spec.view) views = reserve((size_t)1 << 34);
  } else {
    fp_buf[0] = reserve((size_t)1 << 38);
    fp_buf[1] = reserve((size_t)1 << 38);
    fp_valid_buf[0] = reserve((size_t)1 << 30);
    fp_valid_buf[1] = reserve((size_t)1 << 30);
    if (!fp_notrace) {
      fp_tr_buf = reserve((size_t)1 << 35);
      fp_tr_open();
    }
    fp_cur = 1;
  }
  tl_error_hook = on_error;
  tl_flush_hook = on_fail;
#if defined(TLAC_WORK)
  BATCH = 0;
#elif defined(TLAC_DUMP_DOT)
  BATCH = !LIVE && !dot_fp && !tl_spec.view;
#else
  BATCH = !LIVE && !tl_spec.view;
#endif
  bflush_fn = NW == 2 ? bflush_2 : NW == 4 ? bflush_4 : NW == 3 ? bflush_3 : NW == 1 ? bflush_1 : bflush_g;
  fp_bflush_fn = NW == 2 ? fp_bflush_2 : NW == 4 ? fp_bflush_4 : NW == 3 ? fp_bflush_3 : NW == 1 ? fp_bflush_1 : fp_bflush_g;
  CHUNK_IX = LIVE ? 1 : 64;
  if (LIVE) {
    GSP = tl_spec.glive->nsp;
    GAP = tl_spec.glive->nap;
    SW = (GSP + tl_spec.glive->nstut + 63) / 64;
    if (!SW) SW = 1;
    ES = 1 + (GAP + 31) / 32;
    sbits = reserve((size_t)SW << 35);
    ipend = reserve((size_t)1 << 29);
    eix = reserve((size_t)1 << 35);
    elogs = calloc((size_t)NT, sizeof(elog_t));
  }
  NMAX = tl_spec.nmax;
  const char *dd = getenv("TLAC_DISK");
  if (dd && *dd) {
#ifdef TLAC_DUMP_DOT
    if (dot_fp) { printf("TLAC_DISK refused: TLAC_DUMP_DOT needs the in-memory state table\n"); fflush(stdout); _exit(4); }
#endif
#ifdef TLAC_WORK
    printf("TLAC_DISK refused: TLAC_WORK needs the in-memory state table\n"); fflush(stdout); _exit(4);
#endif
    const char *why = LIVE ? "temporal properties" : NULL;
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
    if (FP_MODE) {
      fp_mx = calloc((size_t)NMAX, sizeof(fp_max_t));
      if (!fp_mx) { perror("calloc"); exit(75); }
      for (int k = 0; k < NMAX; k++) {
        fp_mx[k].w = calloc((size_t)(NW ? NW : 1), sizeof(uint32_t));
        if (!fp_mx[k].w) { perror("calloc"); exit(75); }
      }
    }
  }
  if (sigsetjmp(so_jb, 1)) { so_armed = 0; tl_fail_so(); }
  so_armed = 1;
  tl_phase = PH_CONST;
  tl_spec.consts();
  if (tl_spec.typed) {
    untyped_ix = malloc((size_t)(NS ? NS : 1) * sizeof(int));
    if (!untyped_ix) { perror("malloc"); exit(75); }
    for (int i = 0; i < NS; i++) if (!tl_spec.typed[i]) untyped_ix[n_untyped++] = i;
    ALL_TYPED = (n_untyped == 0);
  }
  lvl_viol.vals = calloc((size_t)(NV ? NV : 1), sizeof(V));
  if (!lvl_viol.vals) { perror("calloc"); exit(75); }
  V s0[2 * NS];
  tl_unassigned(s0, NS);
  tl_phase = PH_INIT;
  tl_spec.init(s0);
  tl_phase = PH_NONE;
  if (FP_MODE) {
    fp_close_chunk();
    if (lvl_viol.kind) lvl_viol_report();
    ninit = distinct();
    fp_cur_alloc = atomic_load(&nalloc);
    fp_prev_distinct = ninit;
    if (ninit && NW) {
      fp_init_states = malloc((size_t)ninit * (size_t)NW * 4u);
      if (!fp_init_states) { perror("malloc"); exit(75); }
      memcpy(fp_init_states, fp_buf[0], (size_t)ninit * (size_t)NW * 4u);
    }
    fp_cur = 0;
    atomic_store(&nalloc, 0);
  } else {
    close_chunk();
    if (lvl_viol.kind) lvl_viol_report();
    ninit = atomic_load(&nalloc);
  }
  printf("Finished computing initial states: %llu distinct states generated.\n", (unsigned long long)distinct());
  if (tl_spec.noact && ninit) tl_oskip = 1, tl_fail(75 | TL_LOCAL, "No next state actions defined to generate successor states from.");
  lvl_lo = 0;
  lvl_hi = ninit;
  lvl_chunk = calc_chunk(lvl_hi - lvl_lo);
  atomic_store(&next_ix, 0);
  const char *ms = getenv("TLAC_MAX_STATES");
  if (ms && *ms) {
    unsigned long long v = strtoull(ms, NULL, 10);
    if (v > 0) max_states = (uint64_t)v;
  }
  const char *md = getenv("TLAC_MAX_DEPTH");
  if (md && *md) {
    unsigned long long v = strtoull(md, NULL, 10);
    if (v > 0) max_depth = (uint64_t)v;
  }
  const char *to = getenv("TLAC_TIMEOUT_SEC");
  if (to && *to) {
    double v = atof(to);
    if (v > 0.0) timeout_sec = v;
  }
  has_limits = (max_states != 0 || timeout_sec > 0.0);
  pthread_barrier_init(&bar, NULL, (unsigned)NT);
#ifdef TLAC_WORK
  signal(SIGTERM, on_term); signal(SIGINT, on_term);
#else
  if (NMAX || ddir || getenv("TLAC_MEMSTATS")) { signal(SIGTERM, on_term); signal(SIGINT, on_term); }
#endif
  pthread_t *th = calloc((size_t)NT, sizeof(pthread_t));
  if (ddir) {
    dinit();
    for (int i = 1; i < NT; i++) pthread_create(&th[i], NULL, dworker, (void *)(intptr_t)i);
    dworker((void *)(intptr_t)0);
    for (int i = 1; i < NT; i++) pthread_join(th[i], NULL);
    bfsdone = 1;
    if (NMAX) max_print();
    printf("Model checking completed. No error has been found.\n");
    finish(0);
  }
  if (max_states && distinct() >= max_states) atomic_store(&early_stop, STOP_STATES);
  else if (timeout_sec > 0.0 && elapsed() >= timeout_sec) atomic_store(&early_stop, STOP_TIMEOUT);
  if (!atomic_load(&early_stop)) {
    void *(*wfn)(void *) = FP_MODE ? fp_worker : worker;
    for (int i = 1; i < NT; i++) pthread_create(&th[i], NULL, wfn, (void *)(intptr_t)i);
    wfn((void *)(intptr_t)0);
    for (int i = 1; i < NT; i++) pthread_join(th[i], NULL);
  }
  int truncated = atomic_load(&early_stop);
#ifdef TLAC_DUMP_DOT
  dot_close(truncated == 0);
#endif
  tl_qs();
  in_search = 0;
  if (!truncated) bfsdone = 1;
  if (NMAX) max_print();
#ifdef TLAC_WORK
  analyzing = 1;
  work_analyze(truncated != 0);
#endif
  if (truncated) {
    if (truncated == STOP_TERM) {
      printf("Terminated.\n");
      finish(143);
    }
    if (truncated == STOP_STATES) printf("Stopped at state limit (%llu distinct states).\n", (unsigned long long)distinct());
    else if (truncated == STOP_DEPTH) printf("Stopped at depth limit (%llu).\n", (unsigned long long)lvl_depth);
    else if (truncated == STOP_TIMEOUT) printf("Stopped at timeout (%.2fs).\n", timeout_sec);
    finish(0);
  }
  if (LIVE) live_check();
  printf("Model checking completed. No error has been found.\n");
  finish(0);
}
