#define _GNU_SOURCE
#include "tlac.h"
#include <stdarg.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <stdatomic.h>
#include <pthread.h>
#include <unistd.h>
#if defined(__AVX512F__) && defined(__AVX512VL__) && defined(__AVX512BW__) && !defined(TLAC_NO_SIMD)
#include <immintrin.h>
#define TLAC_SIMD_AVX512 1
#elif defined(__AVX2__) && !defined(TLAC_NO_SIMD)
#include <immintrin.h>
#define TLAC_SIMD_AVX2 1
#endif

uint32_t *tl_heap;
uint64_t *tl_off;
static _Atomic uint64_t heap_top, nvals[8];
static __thread uint64_t h_cur, h_end, id_cur[8], id_end[8];
#define HCHUNK (1u << 18)
#define IDCHUNK 4096u
#define NSTRIPE 4096u
typedef struct { uint64_t cap; _Atomic uint8_t *fp; _Atomic uint32_t slot[]; } itab_t;
typedef struct { atomic_int lk; _Atomic(itab_t *) tab; uint64_t cnt; } __attribute__((aligned(64))) stripe_t;
static stripe_t stripes[NSTRIPE];
typedef struct { void *p; uint64_t bytes, tag; } ret_t;
static ret_t *ret;
static uint64_t ret_n, ret_cap, ret_bytes;
static _Atomic uint64_t ret_pend, epoch;
static atomic_int ret_lk;
__thread uint32_t *tl_ta;
__thread int tl_transient;
__thread uint64_t tl_ta_top;
__thread uint64_t tl_ep_gen;
__thread const V *tl_ep_s0;
static __thread uint64_t ta_hw, ev_top, tl_pin_top;
static __thread uint32_t *tl_ev;
#define TA_WORDS (1ull << 30)
#define TA_PIN_WORDS (1ull << 16)
#define TA_PIN_BASE (TA_WORDS - TA_PIN_WORDS)
#define TA_KEEP (1ull << 20)
static __thread V *tmp_base;
static __thread size_t tmp_top;
static pthread_mutex_t err_mu = PTHREAD_RECURSIVE_MUTEX_INITIALIZER_NP;
#define STR_CAP (1u << 24)
static const char **strnames;
static _Atomic uint32_t nstr;
static const char **mvnames;
static char *mvtypes;
int tl_mv_any_typed;
#define mv_any_typed tl_mv_any_typed
static uint32_t nmvnames;
V VEMPTY_SET, VEMPTY_SEQ, VBOOL_SET;
void (*tl_error_hook)(int code, const char *msg, int local);
__thread void (*tl_flush_hook)(void);
__thread void (*tl_nested_hook)(int code);
static void pre_fail(void) { if (tl_flush_hook) tl_flush_hook(); }
#define ENUM_LIMIT (1ull << 28)

static void *reserve(size_t bytes) {
  void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) { perror("mmap"); exit(75); }
  return p;
}

void tl_err_lock(void) { pthread_mutex_lock(&err_mu); flockfile(stdout); }

#if defined(__x86_64__) || defined(__i386__)
#define CPU_RELAX() __builtin_ia32_pause()
#elif defined(__aarch64__)
#define CPU_RELAX() __asm__ __volatile__("yield")
#else
#define CPU_RELAX() ((void)0)
#endif

static inline void spin_lock(atomic_int *l) {
  for (;;) {
    if (!atomic_exchange_explicit(l, 1, memory_order_acquire)) return;
    while (atomic_load_explicit(l, memory_order_relaxed)) CPU_RELAX();
  }
}
static inline void spin_unlock(atomic_int *l) { atomic_store_explicit(l, 0, memory_order_release); }

__thread int tl_phase, tl_aid = -1;
__thread uint32_t tl_actseq;
__thread const V *tl_phstate;
int tl_oskip;
#ifdef TLAC_LAZY_FCN
__thread int tl_keep_lazy;
__thread int tl_in_init;
__thread int tl_no_cache;
__thread int tl_any_lazy;
__thread uint64_t tl_lazy_min = UINT64_MAX;
static __thread uint32_t tl_lazy_memo_n;
static __thread uint32_t lzm_n;
#endif

static int is_fin(V s);

_Noreturn void tl_fail(int code, const char *fmt, ...) {
  int local = (code & TL_LOCAL) != 0;
  code &= ~TL_LOCAL;
#ifdef TLAC_LAZY_FCN
  tl_keep_lazy = 0;
  tl_in_init = 0;
  tl_no_cache = 0;
  tl_lazy_memo_n = 0;
#endif
  if (tl_nested_hook) tl_nested_hook(code);
  pre_fail();
  va_list ap;
  char *m = NULL;
  va_start(ap, fmt);
  if (vasprintf(&m, fmt, ap) < 0) m = (char *)fmt;
  va_end(ap);
  tl_err_lock();
  fflush(stdout);
  if (tl_error_hook) tl_error_hook(code, m, local);
  printf("Error: %s\n", m);
  fflush(stdout);
  _exit(code > 0 && code != 175 && code != 256 ? code : 75);
}

static uint32_t plen_of(uint32_t w0, uint32_t n) {
  switch (w0 & 0xffu) {
  case K_MV: return 1;
  case K_BOOL: return 1;
  case K_INT: return 2;
  case K_STR: return 1;
  case K_SET: return n;
  case K_FCN:
#ifdef TLAC_LAZY_FCN
    if (w0 & F_LAZY) return n;
#endif
    return (w0 & F_REC) ? n + 1 : 2 * n;
  default: return n;
  }
}

void tl_retire(void *p, uint64_t bytes) {
  spin_lock(&ret_lk);
  if (ret_n == ret_cap) {
    ret_cap = ret_cap ? ret_cap * 2 : 1024;
    ret = realloc(ret, ret_cap * sizeof(ret_t));
    if (!ret) { perror("realloc"); exit(75); }
  }
  ret[ret_n++] = (ret_t){p, bytes, atomic_fetch_add(&epoch, 1)};
  ret_bytes += bytes;
  atomic_store(&ret_pend, ret_n);
  spin_unlock(&ret_lk);
}

static inline uint8_t ifp(uint64_t h) { return (uint8_t)(0x80u | (h >> 57)); }

static inline uint64_t fmix64(uint64_t h) {
  h ^= h >> 33;
  h *= 0xff51afd7ed558ccdull;
  h ^= h >> 33;
  h *= 0xc4ceb9fe1a85ec53ull;
  return h ^ (h >> 33);
}

static inline uint64_t hstep(uint64_t h, uint64_t w) {
  h = (h ^ w) * 0x9e3779b97f4a7c15ull;
  return h ^ (h >> 31);
}

static inline uint64_t ihash(uint32_t w0, uint32_t n, const uint32_t *pay, uint32_t pl) {
  uint32_t cw0 = w0 & ~F_FCN;
  uint64_t h = hstep(0x123456789abcdef0ull, ((uint64_t)cw0 << 32) | n);
  if (cw0 == (K_FCN | F_REC)) {
    h = hstep(h, pay[0]);
    pay++;
    pl--;
  } else if (cw0 == (K_FCN | F_SEQ)) {
    pay += n;
    pl = n;
  }
  uint32_t i = 0;
  for (; i + 1 < pl; i += 2) h = hstep(h, (uint64_t)pay[i] | ((uint64_t)pay[i + 1] << 32));
  if (i < pl) h = hstep(h, pay[i]);
  return fmix64(h);
}

static uint64_t rs_hash(V v) {
  const tl_rchunk *c = rchunk(v);
  uint32_t *x = rs_vals(v);
  uint64_t h = hstep(hstep(0x123456789abcdef0ull, ((uint64_t)(K_FCN | F_REC) << 32) | c->n), c->shape);
  uint32_t i = 0;
  for (; i + 1 < c->n; i += 2) h = hstep(h, (uint64_t)x[i] | ((uint64_t)x[i + 1] << 32));
  if (i < c->n) h = hstep(h, x[i]);
  return fmix64(h);
}
static inline uint64_t itab_bytes(uint64_t cap) { return sizeof(itab_t) + cap * (sizeof(uint32_t) + 1); }

static void stripe_grow(stripe_t *s) {
  itab_t *o = atomic_load_explicit(&s->tab, memory_order_relaxed);
  uint64_t ocap = o ? o->cap : 0;
  uint64_t ncap = ocap ? ocap * 2 : 32;
  itab_t *n = calloc(1, itab_bytes(ncap));
  if (!n) { perror("calloc"); exit(75); }
  n->cap = ncap;
  n->fp = (_Atomic uint8_t *)(n->slot + ncap);
  for (uint64_t i = 0; i < ocap; i++) {
    uint8_t f = atomic_load_explicit(&o->fp[i], memory_order_relaxed);
    if (!f) continue;
    uint32_t id = atomic_load_explicit(&o->slot[i], memory_order_relaxed);
    uint64_t j = (VRS(id - 1) ? (uint32_t)rs_hash(id - 1) : tl_heap[tl_off[id - 1] + 2]) & (ncap - 1);
    while (atomic_load_explicit(&n->fp[j], memory_order_relaxed)) j = (j + 1) & (ncap - 1);
    atomic_store_explicit(&n->slot[j], id, memory_order_relaxed);
    atomic_store_explicit(&n->fp[j], f, memory_order_relaxed);
  }
  atomic_store_explicit(&s->tab, n, memory_order_release);
  if (o) tl_retire(o, itab_bytes(ocap));
}

static inline int ient_eq(uint32_t id, uint32_t w0, uint32_t n, uint64_t h, const uint32_t *pay, uint32_t pl) {
  uint32_t cw0 = w0 & ~F_FCN;
  if (VRS(id - 1)) {
    const tl_rchunk *c = rchunk(id - 1);
    if (cw0 != (K_FCN | F_REC) || c->n != n || c->shape != pay[0]) return 0;
    const uint32_t *rv = rs_vals(id - 1), *pv = pay + 1;
    for (uint32_t i = 0; i < n; i++) if (rv[i] != pv[i]) return 0;
    return 1;
  }
  uint32_t *e = tl_heap + tl_off[id - 1];
  if ((e[0] & ~F_FCN) != cw0 || e[1] != n || e[2] != (uint32_t)h || e[3] != (uint32_t)(h >> 32)) return 0;
  if (cw0 == (K_FCN | F_SEQ)) { e += 4 + n; pay += n; pl = n; }
  else e += 4;
  if (pl <= 8) {
    for (uint32_t i = 0; i < pl; i++) if (e[i] != pay[i]) return 0;
    return 1;
  }
  return memcmp(e, pay, (size_t)pl * 4) == 0;
}

static inline int64_t iprobe(itab_t *tb, uint32_t w0, uint32_t n, uint64_t h, const uint32_t *pay, uint32_t pl, uint64_t *slot) {
  uint64_t j = (uint32_t)h & (tb->cap - 1);
  uint8_t f = ifp(h);
  for (;;) {
    uint8_t x = atomic_load_explicit(&tb->fp[j], memory_order_acquire);
    if (!x) { *slot = j; return -1; }
    if (x == f) {
      uint32_t id = atomic_load_explicit(&tb->slot[j], memory_order_relaxed);
      if (ient_eq(id, w0, n, h, pay, pl)) return (int64_t)id - 1;
    }
    j = (j + 1) & (tb->cap - 1);
  }
}

#define NTHR 1024
static _Atomic int nthr;
typedef struct { _Atomic uint64_t seen; uint64_t cur, peak, rs_cnt, rs_words; } __attribute__((aligned(64))) tslot_t;
static tslot_t tslots[NTHR];
static __thread int thr_ix = NTHR;
#ifdef TLAC_COUNT
__thread uint64_t *tl_cnt;
__thread int tl_site;
static uint64_t *cnt_thr[NTHR];
#endif
static _Atomic uint64_t rs_next;
tl_rchunk tl_rch[1u << (28 - RSHIFT)];
typedef struct { V shape; uint32_t cur, end; } rcur_t;
static __thread rcur_t *rc_tab;
static __thread uint32_t rc_cap, rc_cnt;
typedef struct { uint64_t h; V id; uint32_t pad; } rc_ent;
#ifndef TLAC_NOFAST
static __thread rc_ent rcache[256];
#endif
#define UMEMO_N 4096u
#define UMEMO_M (UMEMO_N - 1u)
#define PMEMO_N 32u
#define PMEMO_M (PMEMO_N - 1u)
enum { UM_DEL = 1, UM_ADD = 2, UM_APP = 3, UM_STA = 4, UM_TAIL = 5, UM_UPD = 6 };
typedef struct { uint64_t k0; uint32_t meta; V res; } umemo_t;
typedef struct { uint64_t k0; uint32_t meta, off, gen, pad; } pmemo_t;
static __thread umemo_t *umemo;
static __thread pmemo_t pmemo[PMEMO_N];
static __thread uint32_t pmemo_n, pmemo_gen;

static inline uint32_t umemo_ix(uint64_t k0, uint32_t meta) {
  uint64_t h = (k0 ^ ((uint64_t)meta * 0x9e3779b97f4a7c15ull)) * 0xbf58476d1ce4e5b9ull;
  return (uint32_t)(h >> 52) & UMEMO_M;
}

static inline V umemo_get(uint64_t k0, uint32_t meta) {
#ifdef TLAC_NOFAST
  return VNONE;
#endif
  if (__builtin_expect(!umemo, 0)) return VNONE;
  umemo_t *e = &umemo[umemo_ix(k0, meta)];
  if (e->meta == meta && e->k0 == k0) return e->res;
  return VNONE;
}

static inline void umemo_put(uint64_t k0, uint32_t meta, V res) {
#ifdef TLAC_NOFAST
  return;
#endif
  if (__builtin_expect(!umemo, 0)) {
    umemo = calloc(UMEMO_N, sizeof(umemo_t));
    if (!umemo) { perror("calloc"); exit(75); }
  }
  umemo_t *e = &umemo[umemo_ix(k0, meta)];
  e->k0 = k0;
  e->meta = meta;
  e->res = res;
}

#define FWD 0xFFFFFFFFu
#define PERS 0xFFFFFFFEu
#define PMEMO 0xFFFFFFFDu

static inline void pmemo_tag(uint32_t *e, V id, uint64_t k0, uint32_t meta) {
#ifdef TLAC_NOFAST
  return;
#endif
  uint32_t pi = pmemo_n++ & PMEMO_M;
  pmemo[pi].k0 = k0;
  pmemo[pi].meta = meta;
  pmemo[pi].off = id & VIDX;
  pmemo[pi].gen = pmemo_gen;
  e[2] = pi;
  e[3] = PMEMO;
}

static uint64_t halloc(uint64_t words) {
  if (h_cur + words > h_end) {
    uint64_t sz = words > HCHUNK ? words : HCHUNK;
    h_cur = atomic_fetch_add_explicit(&heap_top, sz, memory_order_relaxed);
    h_end = h_cur + sz;
  }
  uint64_t r = h_cur;
  h_cur += words;
  return r;
}

static V idalloc(uint32_t kind) {
  if (id_cur[kind] == id_end[kind]) {
    id_cur[kind] = atomic_fetch_add_explicit(&nvals[kind], IDCHUNK, memory_order_relaxed);
    id_end[kind] = id_cur[kind] + IDCHUNK;
    if (id_end[kind] > VIDX) tl_fail(75 | TL_LOCAL, "value table full");
  }
  return (V)(kind << VKSHIFT) | (V)id_cur[kind]++;
}

static rcur_t *rc_get(V shape) {
  if ((rc_cnt + 1) * 2 > rc_cap) {
    uint32_t oc = rc_cap, nc = oc ? oc * 2 : 64;
    rcur_t *t = calloc(nc, sizeof(rcur_t));
    if (!t) { perror("calloc"); exit(75); }
    for (uint32_t i = 0; i < oc; i++) {
      if (!rc_tab[i].shape) continue;
      uint32_t j = (uint32_t)(((uint64_t)rc_tab[i].shape * 0x9e3779b97f4a7c15ull) >> 32) & (nc - 1);
      while (t[j].shape) j = (j + 1) & (nc - 1);
      t[j] = rc_tab[i];
    }
    free(rc_tab);
    rc_tab = t;
    rc_cap = nc;
  }
  uint32_t j = (uint32_t)(((uint64_t)shape * 0x9e3779b97f4a7c15ull) >> 32) & (rc_cap - 1);
  while (rc_tab[j].shape && rc_tab[j].shape != shape) j = (j + 1) & (rc_cap - 1);
  if (!rc_tab[j].shape) { rc_tab[j].shape = shape; rc_cnt++; }
  return &rc_tab[j];
}

static V rs_alloc(V shape, uint32_t n) {
  rcur_t *c = rc_get(shape);
  if (c->cur == c->end) {
    uint64_t k = atomic_fetch_add_explicit(&rs_next, 1, memory_order_relaxed);
    if (k >= (1u << (28 - RSHIFT))) return VNONE;
    uint64_t off = atomic_fetch_add_explicit(&heap_top, (uint64_t)n << RSHIFT, memory_order_relaxed);
    tl_rch[k] = (tl_rchunk){off, shape, n};
    c->cur = (uint32_t)(k << RSHIFT);
    c->end = c->cur + (1u << RSHIFT);
  }
  if (thr_ix < NTHR) { tslots[thr_ix].rs_cnt++; tslots[thr_ix].rs_words += n; }
  return (K_RS << VKSHIFT) | c->cur++;
}

static V intern(uint32_t w0, uint32_t n, const uint32_t *pay) {
  uint32_t kind = w0 & 0xffu;
  uint32_t pl = plen_of(w0, n);
#if defined(TLAC_LAZY_FCN) && defined(TLAC_ASSERT_LAZY)
  if ((w0 & (F_LAZY | F_HAS_LAZY)) || (kind == K_LAZY && ((w0 >> 16) & 0xffu) == L_THUNK)) {
    fprintf(stderr, "TLAC_ASSERT_LAZY: intern lazy\n");
    abort();
  }
  if (kind == K_SET || kind == K_FCN || kind == K_LAZY) {
    uint32_t st = (w0 & F_SEQ) ? n : (w0 & F_REC) ? 1u : 0u;
    for (uint32_t i = st; i < pl; i++) if ((pay[i] & VT) && pay[i] != VNONE) {
      fprintf(stderr, "TLAC_ASSERT_LAZY: intern VT child\n");
      abort();
    }
  }
#endif
  uint64_t h = ihash(w0, n, pay, pl);
#ifdef TLAC_NOFAST
  rc_ent *ce = NULL;
#else
  rc_ent *ce = (w0 & ~F_FCN) == (K_FCN | F_REC) ? &rcache[h & 255u] : NULL;
#endif
  if (ce && ce->id && ce->h == h && ient_eq(ce->id + 1, w0, n, h, pay, pl)) {
    TLC(TLC_IHIT);
    return ce->id;
  }
  stripe_t *s = &stripes[(h >> 44) & (NSTRIPE - 1)];
  uint64_t slot = 0;
  itab_t *tb = atomic_load_explicit(&s->tab, memory_order_acquire);
  if (tb) {
    int64_t r = iprobe(tb, w0, n, h, pay, pl, &slot);
    if (r >= 0) {
      if (ce) { ce->h = h; ce->id = (V)r; }
      TLC(TLC_IHIT);
      return (V)r;
    }
  }
  spin_lock(&s->lk);
  tb = atomic_load_explicit(&s->tab, memory_order_relaxed);
  if (!tb || (s->cnt + 1) * 5 > tb->cap * 4) { stripe_grow(s); tb = atomic_load_explicit(&s->tab, memory_order_relaxed); }
  int64_t r = iprobe(tb, w0, n, h, pay, pl, &slot);
  if (r >= 0) {
    spin_unlock(&s->lk);
    if (ce) { ce->h = h; ce->id = (V)r; }
    TLC(TLC_IHIT);
    return (V)r;
  }
  V id = w0 == (K_FCN | F_REC) && n <= 4096 && !(pay[0] & VT) ? rs_alloc(pay[0], n) : VNONE;
  if (id != VNONE) memcpy(rs_vals(id), pay + 1, (size_t)n * 4);
  else {
    id = idalloc(kind);
    uint64_t off = halloc(4 + pl);
    uint32_t *e = tl_heap + off;
    e[0] = w0; e[1] = n; e[2] = (uint32_t)h; e[3] = (uint32_t)(h >> 32);
    if (pl) memcpy(e + 4, pay, (size_t)pl * 4);
    tl_off[id] = off;
  }
  atomic_store_explicit(&tb->slot[slot], id + 1, memory_order_relaxed);
  atomic_store_explicit(&tb->fp[slot], ifp(h), memory_order_release);
  s->cnt++;
  spin_unlock(&s->lk);
  if (ce) { ce->h = h; ce->id = id; }
  TLC(TLC_INEW);
  return id;
}

#ifdef TLAC_LAZY_FCN
static inline uint32_t children_has_lazy(uint32_t w0, uint32_t n, const uint32_t *pay, uint32_t pl) {
  uint32_t kind = w0 & 0xffu;
  if (kind != K_SET && kind != K_FCN && kind != K_LAZY) return 0;
  uint32_t st = (w0 & F_SEQ) ? n : (w0 & F_REC) ? 1u : 0u;
  for (uint32_t i = st; i < pl; i++) if (VHASLAZY(pay[i])) return F_HAS_LAZY;
  return 0;
}
#endif

static V mkv(uint32_t w0, uint32_t n, const uint32_t *pay) {
  uint32_t kind = w0 & 0xffu, pl = plen_of(w0, n);
  int use_ta = tl_transient;
#ifdef TLAC_LAZY_FCN
  if (!use_ta && __builtin_expect(tl_any_lazy, 0) && (kind == K_SET || kind == K_FCN || kind == K_LAZY)) {
    uint32_t st = (w0 & F_SEQ) ? n : (w0 & F_REC) ? 1u : 0u;
    for (uint32_t i = st; i < pl; i++) if ((pay[i] & VT) && pay[i] != VNONE) { use_ta = 1; break; }
  }
#endif
  if (!use_ta) return intern(w0, n, pay);
  TLC(TLC_TRANS);
  uint64_t words = (4 + pl + 3) & ~3ull;
  if (tl_ta_top + words > TA_PIN_BASE) tl_fail(75 | TL_LOCAL, "transient arena full: one expansion built more than 4 GiB of intermediate values");
  uint32_t *e = tl_ta + tl_ta_top;
#ifdef TLAC_LAZY_FCN
  if (__builtin_expect(tl_any_lazy, 0)) w0 = (w0 & ~F_HAS_LAZY) | children_has_lazy(w0, n, pay, pl);
#endif
  e[0] = w0; e[1] = n; e[2] = 0; e[3] = 0;
  memcpy(e + 4, pay, (size_t)pl * 4);
  V id = VT | (kind << VKSHIFT) | (V)(tl_ta_top >> 2);
  tl_ta_top += words;
  TL_CHECK_HAS_LAZY(id);
  return id;
}

void tl_offline(void) { if (thr_ix < NTHR) atomic_store(&tslots[thr_ix].seen, UINT64_MAX); }

void tl_qs(void) {
  if (thr_ix < NTHR) atomic_store(&tslots[thr_ix].seen, atomic_load(&epoch));
  atomic_thread_fence(memory_order_seq_cst);
  if (!atomic_load_explicit(&ret_pend, memory_order_relaxed) || atomic_exchange_explicit(&ret_lk, 1, memory_order_acquire)) return;
  uint64_t lo = UINT64_MAX;
  int nt = atomic_load(&nthr);
  for (int i = 0; i < nt && i < NTHR; i++) { uint64_t s = atomic_load(&tslots[i].seen); if (s < lo) lo = s; }
  void *to_free[256];
  size_t nf = 0;
  uint64_t w = 0;
  for (uint64_t i = 0; i < ret_n; i++) {
    if (ret[i].tag < lo && nf < 256) { to_free[nf++] = ret[i].p; ret_bytes -= ret[i].bytes; }
    else ret[w++] = ret[i];
  }
  ret_n = w;
  atomic_store(&ret_pend, ret_n);
  spin_unlock(&ret_lk);
  for (size_t i = 0; i < nf; i++) free(to_free[i]);
}

void tl_ep_reset(void) {
  tl_ep_gen++;
  tl_ep_s0 = NULL;
  tl_pin_top = TA_PIN_BASE;
}

V tl_ep_pin(V v) {
  if (v == VNONE || !(v & VT)) return v;
  uint64_t off = (uint64_t)(v & VIDX) << 2;
  if (off >= TA_PIN_BASE) return v;
  uint32_t *e = tl_ta + off;
  if (e[3] == PERS) return e[2];
  uint32_t w0 = e[0], kind = w0 & 0xffu, n = e[1], pl = plen_of(w0, n);
  uint64_t words = (4 + (uint64_t)pl + 3) & ~3ull;
  if (tl_pin_top + words > TA_WORDS) return tl_persist(v);
  uint64_t no = tl_pin_top;
  tl_pin_top += words;
  uint32_t *d = tl_ta + no;
  d[0] = w0; d[1] = n; d[2] = 0; d[3] = 0;
  if (kind == K_SET || kind == K_FCN || kind == K_LAZY) {
    uint32_t st = (w0 & F_SEQ) ? n : (w0 & F_REC) ? 1u : 0u;
#ifdef TLAC_LAZY_FCN
    if ((w0 & F_LAZY) || (kind == K_LAZY && ((w0 >> 16) & 0xffu) == L_THUNK)) st = LZF_HDR;
#endif
    if (st) memcpy(d + 4, e + 4, (size_t)st * 4);
    for (uint32_t i = st; i < pl; i++) d[4 + i] = tl_ep_pin(e[4 + i]);
  } else if (pl) {
    memcpy(d + 4, e + 4, (size_t)pl * 4);
  }
  return VT | (kind << VKSHIFT) | (V)(no >> 2);
}

#ifdef TLAC_LAZY_FCN
V tl_ep_pin_lz(V v) {
  if (v == VNONE || !(v & VT)) return v;
  uint64_t off = (uint64_t)(v & VIDX) << 2;
  if (off >= TA_PIN_BASE) return v;
  uint32_t *e = tl_ta + off;
  if (e[3] == PERS) return e[2];
  uint32_t w0 = e[0], kind = w0 & 0xffu, n = e[1], pl = plen_of(w0, n);
  uint64_t words = (4 + (uint64_t)pl + 3) & ~3ull;
  if (tl_pin_top + words > TA_WORDS) return VNONE;
  uint64_t no = tl_pin_top;
  tl_pin_top += words;
  uint32_t *d = tl_ta + no;
  d[0] = w0; d[1] = n; d[2] = 0; d[3] = 0;
  if (kind == K_SET || kind == K_FCN || kind == K_LAZY) {
    uint32_t st = (w0 & F_SEQ) ? n : (w0 & F_REC) ? 1u : 0u;
    if ((w0 & F_LAZY) || (kind == K_LAZY && ((w0 >> 16) & 0xffu) == L_THUNK)) st = LZF_HDR;
    if (st) memcpy(d + 4, e + 4, (size_t)st * 4);
    for (uint32_t i = st; i < pl; i++) {
      V c = e[4 + i];
      if (c == VNONE) { d[4 + i] = VNONE; continue; }
      V pc = tl_ep_pin_lz(c);
      if (pc == VNONE) { tl_pin_top = no; return VNONE; }
      d[4 + i] = pc;
    }
  } else if (pl) {
    memcpy(d + 4, e + 4, (size_t)pl * 4);
  }
  return VT | (kind << VKSHIFT) | (V)(no >> 2);
}

static __thread uint64_t *lzm_buf;
static __thread uint32_t lzm_cap;
static void lzm_push(uint64_t off) {
  if (lzm_n == lzm_cap) {
    lzm_cap = lzm_cap ? lzm_cap * 2 : 64;
    lzm_buf = realloc(lzm_buf, (size_t)lzm_cap * sizeof(uint64_t));
    if (!lzm_buf) { perror("realloc"); exit(75); }
  }
  lzm_buf[lzm_n++] = off;
}
static inline uint32_t lzm_slot(uint32_t w0) { (void)w0; return 4u + LZF_HDR; }

typedef struct { tl_mc *c; int n; V r; V k[8]; } tl_lm;
static __thread tl_lm tl_lazy_memo[16];
static void tl_memo_defer(tl_mc *c, int n, const V *k, V r) {
  if (n <= 8 && tl_lazy_memo_n < 16 && c && c->t && !c->off) {
    tl_lm *m = &tl_lazy_memo[tl_lazy_memo_n++];
    m->c = c; m->n = n; m->r = r;
    for (int i = 0; i < n; i++) m->k[i] = k[i];
  }
}
V tl_memo_getp_lazy(tl_mc *c, int n, int np, V *k, V **slot) {
  if (tl_keep_lazy) { *slot = NULL; return VNONE; }
  for (int i = 0; i < n; i++) {
    if (VLAZYT(k[i])) {
      uint32_t *e = tl_ta + ((size_t)(k[i] & VIDX) << 2);
      if (!(e[5] & 1u) && e[4 + LZF_HDR] != VNONE) k[i] = e[4 + LZF_HDR];
    }
  }
  if (!c->off && !c->keep) for (int i = 0; i < np; i++) if ((k[i] & VT) && k[i] != VNONE && !VHASLAZY(k[i])) k[i] = tl_persist(k[i]);
  return tl_memo_get(c, n, k, slot);
}
V tl_memo_put_lazy(tl_mc *c, V *e, int n, const V *k, V r) {
  if (tl_keep_lazy) return r;
  if (VHASLAZY(r)) { tl_memo_defer(c, n, k, r); return r; }
  TLC(TLC_MMISS);
  r = tl_persist(r);
  e = c->t + (size_t)(tl_mhash(n, k) & (c->cap - 1)) * (size_t)(n + 1);
  for (int i = 0; i < n; i++) e[i] = k[i];
  e[n] = r + 1;
  return r;
}
int veq_self_slow(V a) { return VHASLAZY(a) ? veq_slow(a, a) : 1; }
static int tl_v_all_forced(V v) {
  if (!VHASLAZY(v)) return 1;
  uint32_t *e = vp(v), w0 = e[0];
  if (w0 & F_LAZY) {
    V f = e[4 + LZF_HDR];
    return f != VNONE && tl_v_all_forced(f);
  }
  uint32_t kind = w0 & 0xffu;
  if (kind == K_LAZY && ((w0 >> 16) & 0xffu) == L_THUNK) return 0;
  if (kind != K_SET && kind != K_FCN && kind != K_LAZY) return 1;
  uint32_t n = e[1], pl = plen_of(w0, n);
  uint32_t st = (w0 & F_SEQ) ? n : (w0 & F_REC) ? 1u : 0u;
  for (uint32_t i = st; i < pl; i++) if (!tl_v_all_forced(e[4 + i])) return 0;
  return 1;
}
static void tl_lazy_memo_commit(void) {
  uint32_t w = 0;
  for (uint32_t i = 0; i < tl_lazy_memo_n; i++) {
    tl_lm m = tl_lazy_memo[i];
    if (m.c && m.c->t && !m.c->off && tl_v_all_forced(m.r)) {
      V pr = tl_persist(m.r);
      V *e = m.c->t + (size_t)(tl_mhash(m.n, m.k) & (m.c->cap - 1)) * (size_t)(m.n + 1);
      for (int j = 0; j < m.n; j++) e[j] = m.k[j];
      e[m.n] = pr + 1;
    } else {
      tl_lazy_memo[w++] = m;
    }
  }
  tl_lazy_memo_n = w;
}
#endif

void tl_transient_begin(void) {
#ifdef TLAC_LAZY_FCN
  if (tl_lazy_memo_n) { tl_lazy_memo_commit(); tl_lazy_memo_n = 0; }
#endif
  uint64_t hw = ta_hw > tl_ta_top ? ta_hw : tl_ta_top;
  if (thr_ix < NTHR) {
    tslots[thr_ix].cur = hw;
    if (hw > tslots[thr_ix].peak) tslots[thr_ix].peak = hw;
  }
  if (hw > TA_KEEP) {
    madvise(tl_ta + TA_KEEP, (size_t)(hw - TA_KEEP) * 4, MADV_DONTNEED);
    madvise(tl_ev + TA_KEEP, (size_t)(hw - TA_KEEP) * 4, MADV_DONTNEED);
  }
  tl_ta_top = 0;
  ta_hw = 0;
#ifdef TLAC_LAZY_FCN
  lzm_n = 0;
  tl_any_lazy = 0;
  tl_lazy_min = UINT64_MAX;
#endif
  tl_transient = 1;
  pmemo_gen++;
  tl_ep_reset();
}

static V evac(V v, uint64_t m) {
  if (v == VNONE || !(v & VT)) return v;
  uint64_t off = (uint64_t)(v & VIDX) << 2;
  if (off < m || off >= TA_PIN_BASE) return v;
  uint32_t *e = tl_ta + off;
  if (e[3] == FWD || e[3] == PERS) return e[2];
  uint32_t kind = e[0] & 0xffu, n = e[1], pl = plen_of(e[0], n);
  uint64_t words = (4 + pl + 3) & ~3ull, no = ev_top;
  ev_top += words;
  uint32_t *d = tl_ev + no;
  memcpy(d, e, (size_t)(4 + pl) * 4);
  d[2] = 0; d[3] = 0;
  V nid = VT | (kind << VKSHIFT) | (V)((m + no) >> 2);
  e[2] = nid; e[3] = FWD;
  uint32_t st = 0;
#ifdef TLAC_LAZY_FCN
  if (__builtin_expect(tl_any_lazy, 0) && ((d[0] & F_LAZY) || ((d[0] & 0xffu) == K_LAZY && ((d[0] >> 16) & 0xffu) == L_THUNK))) st = LZF_HDR;
#endif
  for (uint32_t i = st; i < pl; i++) d[4 + i] = evac(d[4 + i], m);
  return nid;
}

void tl_release_slow(uint64_t m, V *const *roots, int n) {
  if (tl_ta_top > ta_hw) ta_hw = tl_ta_top;
  int need = 0;
  for (int i = 0; i < n && !need; i++) {
    V v = *roots[i];
    if (v != VNONE && (v & VT)) {
      uint64_t off = (uint64_t)(v & VIDX) << 2;
      need = off >= m && off < TA_PIN_BASE;
    }
  }
#ifdef TLAC_LAZY_FCN
  if (__builtin_expect(tl_any_lazy && (lzm_n || tl_lazy_memo_n), 0)) {
    if (tl_lazy_memo_n) tl_lazy_memo_commit();
    for (uint32_t k = 0; k < lzm_n && !need; k++) {
      uint64_t loff = lzm_buf[k];
      if (loff < m) {
        uint32_t *le = tl_ta + loff;
        V sv = le[lzm_slot(le[0])];
        if (sv != VNONE && (sv & VT)) {
          uint64_t soff = (uint64_t)(sv & VIDX) << 2;
          need = soff >= m && soff < TA_PIN_BASE;
        }
      }
    }
  }
#endif
  if (!need) {
#ifdef TLAC_LAZY_FCN
    if (__builtin_expect(tl_any_lazy, 0)) {
      if (lzm_n) {
        uint32_t w = 0;
        for (uint32_t k = 0; k < lzm_n; k++) if (lzm_buf[k] < m) lzm_buf[w++] = lzm_buf[k];
        lzm_n = w;
      }
      if (tl_lazy_memo_n) {
        uint32_t w = 0;
        for (uint32_t i = 0; i < tl_lazy_memo_n; i++) {
          V rv = tl_lazy_memo[i].r;
          uint64_t roff = (rv & VT) ? ((uint64_t)(rv & VIDX) << 2) : 0;
          if (!(rv & VT) || roff < m || roff >= TA_PIN_BASE) tl_lazy_memo[w++] = tl_lazy_memo[i];
        }
        tl_lazy_memo_n = w;
      }
      if (m <= tl_lazy_min) { tl_any_lazy = 0; tl_lazy_min = UINT64_MAX; }
    }
#endif
    tl_ta_top = m; pmemo_gen++; return;
  }
#ifndef TLAC_NOFAST
  if (tl_ta_top < 16384u) return;
#endif
  V nv[n + 1];
  ev_top = 0;
  for (int i = 0; i < n; i++) nv[i] = evac(*roots[i], m);
  for (int i = 0; i < n; i++) *roots[i] = nv[i];
#ifdef TLAC_LAZY_FCN
  if (__builtin_expect(tl_any_lazy, 0)) {
    if (lzm_n) {
      for (uint32_t k = 0; k < lzm_n; k++) {
        uint64_t loff = lzm_buf[k];
        if (loff < m) {
          uint32_t *le = tl_ta + loff;
          uint32_t sl = lzm_slot(le[0]);
          le[sl] = evac(le[sl], m);
        }
      }
      uint32_t w = 0;
      for (uint32_t k = 0; k < lzm_n; k++) {
        uint64_t loff = lzm_buf[k];
        if (loff < m) { lzm_buf[w++] = loff; continue; }
        uint32_t *le = tl_ta + loff;
        if (le[3] == FWD) lzm_buf[w++] = (uint64_t)(le[2] & VIDX) << 2;
      }
      lzm_n = w;
    }
    if (tl_lazy_memo_n) {
      uint32_t w = 0;
      for (uint32_t i = 0; i < tl_lazy_memo_n; i++) {
        V rv = tl_lazy_memo[i].r;
        if (!(rv & VT)) { tl_lazy_memo[w++] = tl_lazy_memo[i]; continue; }
        uint64_t roff = (uint64_t)(rv & VIDX) << 2;
        if (roff < m || roff >= TA_PIN_BASE) { tl_lazy_memo[w++] = tl_lazy_memo[i]; continue; }
        uint32_t *re = tl_ta + roff;
        if (re[3] == FWD) { tl_lazy_memo[i].r = re[2]; tl_lazy_memo[w++] = tl_lazy_memo[i]; }
      }
      tl_lazy_memo_n = w;
    }
    if (tl_lazy_min > m) tl_lazy_min = m;
  }
#endif
  memcpy(tl_ta + m, tl_ev, (size_t)ev_top * 4);
  tl_ta_top = m + ev_top;
  pmemo_gen++;
}

V tl_persist_slow(V v) {
  uint32_t *e = vp(v);
  if (e[3] == PERS) return e[2];
#ifdef TLAC_LAZY_FCN
  if (e[0] & F_LAZY) {
    V r = tl_persist(fcn_force(v));
    e = vp(v);
    e[2] = r;
    e[3] = PERS;
    TL_CHECK_HAS_LAZY(r);
    return r;
  }
  if ((e[0] & 0xffu) == K_LAZY && ((e[0] >> 16) & 0xffu) == L_THUNK) {
    V r = tl_persist(tl_lzt_force(v, 1));
    e = vp(v);
    e[2] = r;
    e[3] = PERS;
    TL_CHECK_HAS_LAZY(r);
    return r;
  }
#endif
  int has_pm = e[3] == PMEMO;
  uint32_t pi = e[2];
  uint32_t w0 = e[0], n = e[1], pl = plen_of(w0, n);
  uint32_t st = (w0 & F_SEQ) ? n : (w0 & F_REC) ? 1u : 0u;
  int any_t = 0;
  for (uint32_t i = st; i < pl; i++) {
    V x = e[4 + i];
    if ((x & VT) && x != VNONE) { any_t = 1; break; }
  }
  uint32_t iw0 = w0;
#ifdef TLAC_LAZY_FCN
  iw0 &= ~F_HAS_LAZY;
#endif
  V r;
  if (!any_t) {
    r = intern(iw0, n, e + 4);
  } else if (pl <= 32) {
    V p[32];
    if (st) memcpy(p, e + 4, (size_t)st * 4);
    for (uint32_t i = st; i < pl; i++) p[i] = tl_persist(e[4 + i]);
    r = intern(iw0, n, p);
  } else {
    size_t m = tmp_mark();
    V *p = tmp_alloc(pl + 1);
    if (st) memcpy(p, e + 4, (size_t)st * 4);
    for (uint32_t i = st; i < pl; i++) p[i] = tl_persist(e[4 + i]);
    r = intern(iw0, n, p);
    tmp_release(m);
  }
  e = vp(v);
  if (has_pm && pi < PMEMO_N && pmemo[pi].gen == pmemo_gen && pmemo[pi].off == (v & VIDX))
    umemo_put(pmemo[pi].k0, pmemo[pi].meta, r);
  e[2] = r;
  e[3] = PERS;
  TL_CHECK_HAS_LAZY(r);
  return r;
}

void tl_thread_init(void) {
  if (!tl_ta) {
    tl_ta = reserve((size_t)TA_WORDS * 4);
    int k = atomic_fetch_add(&nthr, 1);
    if (k < NTHR) thr_ix = k;
#ifdef TLAC_COUNT
    tl_cnt = calloc((size_t)(tl_spec.nsites + tl_spec.nslots) * TLC_NK, sizeof(uint64_t));
    if (!tl_cnt) { perror("calloc"); exit(75); }
    if (k < NTHR) cnt_thr[k] = tl_cnt;
#endif
  }
  if (!tl_ev) tl_ev = reserve((size_t)TA_WORDS * 4);
  if (!tmp_base) tmp_base = reserve((size_t)1 << 34);
  tmp_top = 0;
  tl_pin_top = TA_PIN_BASE;
}

static int cmp_v32(const void *x, const void *y) { V a = *(const V *)x, b = *(const V *)y; return a < b ? -1 : a > b; }

uint64_t tl_val_bytes(void) {
  uint64_t b = atomic_load(&heap_top) * 4 + ret_bytes;
  for (uint32_t k = 0; k < 8; k++) {
    uint64_t n = atomic_load(&nvals[k]), start = k == K_INT ? VINT_HEAP : 0;
    if (n > start) b += (n - start) * 8;
  }
  for (int i = 0; i < NTHR; i++) b += tslots[i].rs_words * 4;
  for (uint32_t i = 0; i < NSTRIPE; i++) {
    itab_t *tb = atomic_load(&stripes[i].tab);
    if (tb) b += itab_bytes(tb->cap);
  }
  return b;
}

void tl_mem_stats(tl_mem *m) {
  memset(m, 0, sizeof *m);
  for (uint32_t k = 0; k < 8; k++) {
    uint64_t n = atomic_load(&nvals[k]);
    uint64_t start = k == K_INT ? VINT_HEAP : 0;
    if (n <= start) continue;
    m->off += (n - start) * 8;
    for (uint64_t i = start; i < n; i++) {
      V id = (V)(k << VKSHIFT) | (V)i;
      uint64_t o = tl_off[id];
      if (!o && id != VFALSE) continue;
      uint32_t *e = tl_heap + o;
      m->vals[k]++;
      m->payload += (uint64_t)plen_of(e[0], e[1]) * 4;
      m->headers += 16;
    }
  }
  uint64_t nch = atomic_load(&rs_next), words = 0;
  if (nch > (1u << (28 - RSHIFT))) nch = 1u << (28 - RSHIFT);
  for (int i = 0; i < NTHR; i++) { m->slab += tslots[i].rs_cnt; words += tslots[i].rs_words; }
  m->vals[K_FCN] += m->slab;
  m->payload += words * 4;
  V *sh = malloc((nch + 1) * sizeof(V));
  for (uint64_t k = 0; k < nch; k++) { m->tails += (uint64_t)tl_rch[k].n << (RSHIFT + 2); sh[k] = tl_rch[k].shape; }
  m->tails -= words * 4;
  qsort(sh, nch, sizeof(V), cmp_v32);
  for (uint64_t k = 0; k < nch; k++) m->shapes += !k || sh[k] != sh[k - 1];
  free(sh);
  m->heap = atomic_load(&heap_top) * 4;
  m->index = sizeof stripes;
  for (uint32_t i = 0; i < NSTRIPE; i++) {
    itab_t *tb = atomic_load(&stripes[i].tab);
    if (!tb) continue;
    m->index += itab_bytes(tb->cap);
  }
  m->retired = ret_bytes;
  int nt = atomic_load(&nthr);
  for (int i = 0; i < nt && i < NTHR; i++) {
    uint64_t c = tslots[i].cur * 4, p = tslots[i].peak * 4;
    m->ta_cur += c;
    m->ta_sum += p;
    if (p > m->ta_max) m->ta_max = p;
  }
  long pg = sysconf(_SC_PAGESIZE);
  unsigned long sz = 0, rss = 0;
  FILE *f = fopen("/proc/self/statm", "r");
  if (f) { if (fscanf(f, "%lu %lu", &sz, &rss) != 2) rss = 0; fclose(f); }
  m->rss = (uint64_t)rss * (uint64_t)pg;
}

size_t tmp_mark(void) { return tmp_top; }
void tmp_release(size_t m) { tmp_top = m; }
V *tmp_alloc(size_t n) { V *p = tmp_base + tmp_top; tmp_top += n; return p; }

void tl_rt_init(void) {
  tl_heap = reserve((size_t)1 << 37);
  tl_off = reserve((size_t)1 << 34);
  strnames = reserve((size_t)STR_CAP * sizeof(char *));
  atomic_store(&nvals[K_INT], VINT_HEAP);
  tl_thread_init();
  uint32_t f = 0, t = 1;
  intern(K_BOOL, 0, &f);
  intern(K_BOOL, 0, &t);
  VEMPTY_SET = intern(K_SET, 0, NULL);
  VEMPTY_SEQ = intern(K_FCN | F_SEQ, 0, NULL);
  V bb[2] = {VFALSE, VTRUE};
  VBOOL_SET = intern(K_SET, 2, bb);
}

static int is_seqv(V v);

V v_int_slow(int64_t x) {
#ifdef TLAC_WORK
  if (tl_phase != PH_WORK && (x > 2147483647ll || x < -2147483648ll)) tl_fail(255, "overflow");
#else
  if (x > 2147483647ll || x < -2147483648ll) tl_fail(255, "overflow");
#endif
  uint32_t p[2] = {(uint32_t)x, (uint32_t)((uint64_t)x >> 32)};
  return intern(K_INT, 0, p);
}

int64_t int_of_slow(V v) {
  if (VK(v) != K_INT) tl_fail(75, "not an integer");
  uint32_t *d = VD(v);
  return (int64_t)(((uint64_t)d[1] << 32) | d[0]);
}

int truth_slow(V v) {
  if (v == VTRUE) return 1;
  if (v == VFALSE) return 0;
  tl_fail(75, "not a boolean");
}

typedef struct str_blk { struct str_blk *next; size_t used, cap; char data[]; } str_blk;
static str_blk *str_blks;
static uint32_t *stab, stab_cap, stab_n;
static atomic_int stab_lk;

static inline const char *str_name_acq(uint32_t r) {
  return r < atomic_load_explicit(&nstr, memory_order_acquire) && strnames[r] ? strnames[r] : NULL;
}

V v_str(uint32_t rank, const char *name) {
  if (!strnames) strnames = reserve((size_t)STR_CAP * sizeof(char *));
  strnames[rank] = name;
  if (rank >= atomic_load_explicit(&nstr, memory_order_relaxed))
    atomic_store_explicit(&nstr, rank + 1, memory_order_release);
  return (K_STR << VKSHIFT) | rank;
}

static uint64_t str_hash(const char *s, size_t n) {
  uint64_t h = 0xcbf29ce484222325ull;
  for (size_t i = 0; i < n; i++) h = (h ^ (unsigned char)s[i]) * 0x100000001b3ull;
  return h;
}

static void stab_put(uint32_t r) {
  const char *t = strnames[r];
  uint64_t j = str_hash(t, strlen(t)) & (stab_cap - 1);
  while (stab[j]) j = (j + 1) & (stab_cap - 1);
  stab[j] = r + 1;
  stab_n++;
}

V tl_str_of(const char *s, size_t n) {
  if (n == 1 && (unsigned char)s[0] < 128 && tl_chr[(unsigned char)s[0]]) return tl_chr[(unsigned char)s[0]];
  spin_lock(&stab_lk);
  if (!stab || (stab_n + 1) * 2 > stab_cap) {
    free(stab);
    stab_cap = stab_cap ? stab_cap * 2 : 1024;
    while (stab_cap < 2 * (atomic_load_explicit(&nstr, memory_order_relaxed) + 1)) stab_cap *= 2;
    stab = calloc(stab_cap, sizeof(uint32_t));
    if (!stab) { perror("calloc"); exit(75); }
    stab_n = 0;
    uint32_t m = atomic_load_explicit(&nstr, memory_order_relaxed);
    for (uint32_t r = 0; r < m; r++) if (strnames[r]) stab_put(r);
  }
  uint64_t j = str_hash(s, n) & (stab_cap - 1);
  for (; stab[j]; j = (j + 1) & (stab_cap - 1)) {
    const char *t = strnames[stab[j] - 1];
    if (strlen(t) == n && !memcmp(t, s, n)) { V v = (K_STR << VKSHIFT) | (stab[j] - 1); spin_unlock(&stab_lk); return v; }
  }
  uint32_t r = atomic_load_explicit(&nstr, memory_order_relaxed);
  if (r >= STR_CAP) { spin_unlock(&stab_lk); tl_fail(75 | TL_LOCAL, "string table full"); }
  size_t need = n + 1;
  if (!str_blks || str_blks->cap - str_blks->used < need) {
    size_t cap = need > 4096 ? need : 4096;
    str_blk *b = malloc(sizeof(str_blk) + cap);
    if (!b) { perror("malloc"); exit(75); }
    b->next = str_blks;
    b->used = 0;
    b->cap = cap;
    str_blks = b;
  }
  char *c = str_blks->data + str_blks->used;
  str_blks->used += need;
  memcpy(c, s, n);
  c[n] = 0;
  strnames[r] = c;
  stab[j] = r + 1;
  stab_n++;
  atomic_store_explicit(&nstr, r + 1, memory_order_release);
  spin_unlock(&stab_lk);
  return (K_STR << VKSHIFT) | r;
}

static const char *str_txt(V v) {
  const char *s = str_name_acq(v & VIDX);
  return s ? s : "";
}

V v_mv(uint32_t rank, const char *name) {
  if (rank >= nmvnames) {
    uint32_t nn = rank + 64;
    mvnames = realloc(mvnames, nn * sizeof(char *));
    mvtypes = realloc(mvtypes, nn);
    for (uint32_t i = nmvnames; i < nn; i++) { mvnames[i] = NULL; mvtypes[i] = 0; }
    nmvnames = nn;
  }
  mvnames[rank] = name;
  mvtypes[rank] = name && strlen(name) > 2 && name[1] == '_' ? name[0] : 0;
  if (mvtypes[rank]) mv_any_typed = 1;
  return (K_MV << VKSHIFT) | rank;
}

static inline int64_t ival(V v) {
  if (__builtin_expect(!(v & VINT_HEAP), 1))
    return (int64_t)((int32_t)((v & 0x07FFFFFFu) << 5) >> 5);
  uint32_t *d = VD(v);
  return (int64_t)(((uint64_t)d[1] << 32) | d[0]);
}
static inline int is_rec(V f) { TL_ASSERT_NOT_LAZY(f); return VRS(f) || (vp(f)[0] & F_REC); }
static inline int is_reclit(V f) { TL_ASSERT_NOT_LAZY(f); return VRS(f) || ((vp(f)[0] & (F_REC | F_FCN)) == F_REC); }
static inline V rec_shape(V f) { TL_ASSERT_NOT_LAZY(f); return VRS(f) ? rchunk(f)->shape : vp(f)[4]; }
static inline uint32_t *fkeys(V f) { TL_ASSERT_NOT_LAZY(f); return is_rec(f) ? VD(rec_shape(f)) : vp(f) + 4; }
static inline uint32_t *fvals(V f) {
  TL_ASSERT_NOT_LAZY(f);
  if (VRS(f)) return rs_vals(f);
  uint32_t *e = vp(f);
  return (e[0] & F_REC) ? e + 5 : e + 4 + e[1];
}
#ifdef TLAC_LAZY_FCN
#ifdef TLAC_ASSERT_LAZY
int tl_v_has_lazy_walk(V v) {
  if (!(v & VT) || v >= VOOT) return 0;
  uint32_t *e = vp(v), w0 = e[0];
  if (w0 & F_LAZY) return 1;
  uint32_t kind = w0 & 0xffu;
  if (kind == K_LAZY && ((w0 >> 16) & 0xffu) == L_THUNK) return 1;
  if (kind != K_SET && kind != K_FCN && kind != K_LAZY) return 0;
  uint32_t n = e[1], pl = plen_of(w0, n);
  uint32_t st = (w0 & F_SEQ) ? n : (w0 & F_REC) ? 1u : 0u;
  for (uint32_t i = st; i < pl; i++) if (tl_v_has_lazy_walk(e[4 + i])) return 1;
  return 0;
}
#endif

static uint32_t *ta_alloc(uint32_t w0, uint32_t n, uint32_t pl, V *out) {
  uint64_t words = (4 + (uint64_t)pl + 3) & ~3ull;
  if (tl_ta_top + words > TA_PIN_BASE) tl_fail(75 | TL_LOCAL, "transient arena full: one expansion built more than 4 GiB of intermediate values");
  uint64_t off = tl_ta_top;
  uint32_t *e = tl_ta + off;
  e[0] = w0; e[1] = n; e[2] = 0; e[3] = 0;
  *out = VT | ((w0 & 0xffu) << VKSHIFT) | (V)(off >> 2);
  tl_ta_top += words;
  return e;
}

V mk_lzf(uint32_t desc_id, int init_kl, V *s0, V *s1, V dom, const V *caps, uint32_t ncaps) {
  if (tl_ta_top < tl_lazy_min) tl_lazy_min = tl_ta_top;
  tl_any_lazy = 1;
  uint32_t pl = LZF_HDR + 2u + ncaps;
  V id;
  uint32_t *e = ta_alloc(K_FCN | F_LAZY | F_HAS_LAZY, pl, pl, &id);
  e[4] = desc_id;
  e[5] = init_kl ? 1u : 0u;
  uint64_t p0 = (uint64_t)(uintptr_t)s0, p1 = (uint64_t)(uintptr_t)s1;
  e[6] = (uint32_t)p0; e[7] = (uint32_t)(p0 >> 32);
  e[8] = (uint32_t)p1; e[9] = (uint32_t)(p1 >> 32);
  e[4 + LZF_HDR] = VNONE;
  e[4 + LZF_HDR + 1] = dom;
  if (ncaps) memcpy(e + 4 + LZF_HDR + 2, caps, (size_t)ncaps * sizeof(V));
  TL_CHECK_HAS_LAZY(id);
  return id;
}

V mk_lzt(uint32_t fn_id, uint32_t flags, V *s0, V *s1, const V *caps, uint32_t ncaps) {
  if (tl_ta_top < tl_lazy_min) tl_lazy_min = tl_ta_top;
  tl_any_lazy = 1;
  uint32_t pl = LZF_HDR + 1u + ncaps;
  V id;
  uint32_t *e = ta_alloc(K_LAZY | (L_THUNK << 16) | F_HAS_LAZY, pl, pl, &id);
  e[4] = fn_id;
  e[5] = flags;
  uint64_t p0 = (uint64_t)(uintptr_t)s0, p1 = (uint64_t)(uintptr_t)s1;
  e[6] = (uint32_t)p0; e[7] = (uint32_t)(p0 >> 32);
  e[8] = (uint32_t)p1; e[9] = (uint32_t)(p1 >> 32);
  e[4 + LZF_HDR] = VNONE;
  if (ncaps) memcpy(e + 4 + LZF_HDR + 1, caps, (size_t)ncaps * sizeof(V));
  TL_CHECK_HAS_LAZY(id);
  return id;
}

V tl_lzt_force_slow(V t, int cache) {
  if (!VLAZYT(t)) return t;
  uint32_t *e = vp(t);
  if (e[5] & 1u) cache = 0;
  if (cache && e[4 + LZF_HDR] != VNONE) { V r = e[4 + LZF_HDR]; TL_CHECK_HAS_LAZY(r); return r; }
  V r = tl_lzts[e[4]](t);
  if (cache) {
    uint64_t toff = (uint64_t)(t & VIDX) << 2;
    int r_unp = r != VNONE && (r & VT) && ((uint64_t)(r & VIDX) << 2) < TA_PIN_BASE;
    if (toff < TA_PIN_BASE || !r_unp) {
      vp(t)[4 + LZF_HDR] = r;
      if (r_unp) lzm_push(toff);
    }
  }
  TL_CHECK_HAS_LAZY(r);
  return r;
}

#ifndef TLAC_NOFAST
typedef struct { uint64_t g; V f, k0, k1, r; } lzf_ce;
static __thread lzf_ce lzf_ac[256];
#endif

static V lzf_take_except(V f, const V *path, int plen, V nv) {
  V forced = vp(f)[4 + LZF_HDR];
  if (forced != VNONE) return fcn_update(forced, (V *)path, plen, nv);
  uint32_t old_pl = vp(f)[1], new_pl = old_pl + 2u + (uint32_t)plen;
  V id;
  uint32_t *d = ta_alloc(K_FCN | F_LAZY | F_HAS_LAZY, new_pl, new_pl, &id);
  memcpy(d + 4, vp(f) + 4, (size_t)old_pl * sizeof(V));
  d[5] += 2u;
  d[4 + old_pl] = v_int(plen);
  for (int i = 0; i < plen; i++) d[4 + old_pl + 1 + i] = path[i];
  d[4 + old_pl + 1 + plen] = nv;
  TL_CHECK_HAS_LAZY(id);
  return id;
}

static V lzf_apply_sel_slow(V f, V arg, int sel, uint32_t desc, uint32_t fl, uint32_t nexc) {
  V res = VNONE;
  int found = 0;
  uint32_t eoff_s[16], sub_s[16];
  size_t tm = 0;
  uint32_t *eoff = eoff_s, *sub = sub_s;
  int nsub = 0;
  if (nexc) {
    if (nexc > 16) { tm = tmp_mark(); eoff = (uint32_t *)tmp_alloc(nexc); sub = (uint32_t *)tmp_alloc(nexc); }
    uint32_t p = LZF_HDR + 2u + tl_lzfs[desc].ncaps;
    uint32_t *e = vp(f);
    for (uint32_t i = 0; i < nexc; i++) {
      eoff[i] = p;
      p += (uint32_t)ival(e[4 + p]) + 2u;
    }
    for (int i = (int)nexc - 1; i >= 0; i--) {
      uint32_t off = eoff[i];
      uint32_t ep = (uint32_t)ival(vp(f)[4 + off]);
      V k0 = vp(f)[4 + off + 1];
      if (veq(k0, arg)) {
        if (ep == 1u) { res = vp(f)[4 + off + 2]; found = 1; break; }
        sub[nsub++] = off;
      }
    }
  }
  if (!found) {
    if (sel) {
      int sv = tl_keep_lazy;
      tl_keep_lazy = (int)(fl & 1u);
      res = tl_lzfs[desc].apply(f, arg, 1);
      tl_keep_lazy = sv;
      if (res == VNONE) { if (nexc > 16) tmp_release(tm); return VNONE; }
    } else {
      res = tl_lzfs[desc].apply(f, arg, 0);
    }
  }
  for (int j = nsub - 1; j >= 0; j--) {
    uint32_t off = sub[j];
    uint32_t ep = (uint32_t)ival(vp(f)[4 + off]);
    V ps[16];
    size_t ptm = ep - 1u > 16u ? tmp_mark() : 0;
    V *pb = ep - 1u > 16u ? tmp_alloc(ep - 1u) : ps;
    memcpy(pb, vp(f) + 4 + off + 2, (size_t)(ep - 1u) * sizeof(V));
    V nv = vp(f)[4 + off + 1 + ep];
    res = fcn_update(res, pb, (int)(ep - 1u), nv);
    if (ep - 1u > 16u) tmp_release(ptm);
  }
  if (nexc > 16) tmp_release(tm);
  return res;
}

static V lzf_apply_sel(V f, V arg, int sel) {
  if (__builtin_expect(VK(arg) == K_LAZY, 0)) arg = v_norm(arg);
  uint32_t *fe = tl_ta + ((size_t)(f & VIDX) << 2);
  V forced = fe[4 + LZF_HDR];
  if (__builtin_expect(forced != VNONE, 0)) return sel ? fcn_select(forced, &arg, 1) : fcn_apply_slow(forced, arg);
  uint32_t desc = fe[4], fl = fe[5], nexc = fl >> 1;
#ifndef TLAC_NOFAST
  if (__builtin_expect(!nexc && tl_lzfs[desc].pure && tl_transient && tl_phase == PH_NEXT && !tl_no_cache &&
      ((uint64_t)(f & VIDX) << 2) >= TA_PIN_BASE &&
      (V *)(uintptr_t)((uint64_t)fe[6] | ((uint64_t)fe[7] << 32)) == tl_ep_s0, 1)) {
    V ck0 = VNONE, ck1 = VNONE;
    uint32_t ka = VK(arg);
    if (!(arg & VT) && (ka <= K_STR || ka == K_MV)) {
      ck0 = arg;
    } else if (ka == K_FCN && !VRS(arg)) {
      uint32_t *ae = vp(arg);
      if ((ae[0] & F_SEQ) && ae[1] == 2u) {
        V a0 = ae[6], a1 = ae[7];
        uint32_t k0 = VK(a0), k1 = VK(a1);
        if (!((a0 | a1) & VT) && (k0 <= K_STR || k0 == K_MV) && (k1 <= K_STR || k1 == K_MV)) { ck0 = a0; ck1 = a1; }
      }
    }
    if (ck0 != VNONE) {
      uint32_t h = (((uint32_t)ck0 * 31u + (uint32_t)ck1) ^ ((uint32_t)f * 2654435761u)) & 255u;
      lzf_ce *ce = &lzf_ac[h];
      if (ce->g == tl_ep_gen && ce->f == f && ce->k0 == ck0 && ce->k1 == ck1) return ce->r;
      V res;
      if (sel) {
        int sv = tl_keep_lazy;
        tl_keep_lazy = (int)(fl & 1u);
        res = tl_lzfs[desc].apply(f, arg, 1);
        tl_keep_lazy = sv;
      } else {
        res = tl_lzfs[desc].apply(f, arg, 0);
      }
      if (res != VNONE && !(res & VT) && !VHASLAZY(res)) {
        ce->g = tl_ep_gen; ce->f = f; ce->k0 = ck0; ce->k1 = ck1; ce->r = res;
      }
      return res;
    }
  }
#endif
  return lzf_apply_sel_slow(f, arg, sel, desc, fl, nexc);
}

V fcn_force(V f) {
  if (!VLAZYF(f)) return f;
  V r = vp(f)[4 + LZF_HDR];
  if (r != VNONE) { TL_CHECK_HAS_LAZY(r); return r; }
  uint32_t desc = vp(f)[4], fl = vp(f)[5];
  int sv = tl_keep_lazy;
  tl_keep_lazy = (int)(fl & 1u);
  r = tl_lzfs[desc].force(f);
  tl_keep_lazy = sv;
  uint32_t nexc = fl >> 1;
  if (nexc) {
    uint32_t p = LZF_HDR + 2u + tl_lzfs[desc].ncaps;
    for (uint32_t i = 0; i < nexc; i++) {
      uint32_t ep = (uint32_t)ival(vp(f)[4 + p]);
      V ps[16];
      size_t ptm = ep > 16u ? tmp_mark() : 0;
      V *pb = ep > 16u ? tmp_alloc(ep) : ps;
      memcpy(pb, vp(f) + 4 + p + 1, (size_t)ep * sizeof(V));
      V nv = vp(f)[4 + p + 1 + ep];
      r = fcn_update(r, pb, (int)ep, nv);
      if (ep > 16u) tmp_release(ptm);
      p += ep + 2u;
    }
  }
  uint64_t foff = (uint64_t)(f & VIDX) << 2;
  int r_unp = r != VNONE && (r & VT) && ((uint64_t)(r & VIDX) << 2) < TA_PIN_BASE;
  if (foff < TA_PIN_BASE || !r_unp) {
    vp(f)[4 + LZF_HDR] = r;
    if (r_unp) lzm_push(foff);
  }
  TL_CHECK_HAS_LAZY(r);
  return r;
}
#endif

static int is_seqv(V v) { return VK(v) == K_FCN && (VSEQ(v) || VN(v) == 0); }
static int is_fin(V s);
static int can_enum(V s) { return VK(s) == K_SET || (VK(s) == K_LAZY && is_fin(s)); }

static char mv_type(V v) {
  uint32_t r = v & VIDX;
  return r < nmvnames ? mvtypes[r] : 0;
}

static void mv_check(V a, V b) {
  if (!mv_any_typed) return;
  uint32_t ka = VK(a), kb = VK(b);
  if (ka == K_MV && kb == K_MV) {
    char ta = mv_type(a), tb = mv_type(b);
    if (ta && tb && ta != tb) tl_fail(75, "typed model values");
    return;
  }
  if ((ka == K_MV && mv_type(a)) || (kb == K_MV && mv_type(b))) tl_fail(75, "typed model value");
}

V tl_chr[128];

static int is_tup(V a) { return VK(a) == K_FCN && (VN(a) == 0 || VSEQ(a)); }

static int ts_rel(V a, const char *s, size_t n, int eq) {
  uint32_t la = VN(a);
  if (la != n) return eq ? 0 : la < n ? -1 : 1;
  for (uint32_t i = 0; i < la; i++) {
    V e = VD(a)[la + i];
    TL_FORCE_LAZY(e);
    if (VK(e) == K_LAZY) e = v_norm(e);
    unsigned char ch = (unsigned char)s[i];
    V cv = ch < 128 ? tl_chr[ch] : 0;
    if (!cv) tl_fail(75, "Attempted to compare a tuple with a string holding a non-ASCII character");
    int r = is_tup(e) ? ts_rel(e, s + i, 1, eq) : eq ? veq(e, cv) : vcmp(e, cv);
    if (eq ? !r : r != 0) return r;
  }
  return eq;
}

static int ts_str(V a, V b, int eq) {
  const char *t = str_txt(b);
  return ts_rel(a, t, strlen(t), eq);
}

enum { RC_REC, RC_TUP, RC_FD };

static int fcls(V v) { TL_ASSERT_NOT_LAZY(v); return VN(v) == 0 || VSEQ(v) ? RC_TUP : is_rec(v) ? RC_REC : RC_FD; }

static int fcmp_cls(V a, V b, int ca) {
  uint32_t n = VN(a), *k = ca == RC_TUP ? fkeys(b) : fkeys(a), *xa = fvals(a), *xb = fvals(b);
  for (uint32_t i = 0; i < n; i++) {
    if (VK(k[i]) != K_INT) tl_fail(75, "compare");
    int64_t d = ca == RC_TUP ? (int64_t)i + 1 - ival(k[i]) : ival(k[i]) - (int64_t)i - 1;
    if (d) return d < 0 ? -1 : 1;
    int c = vcmp(xa[i], xb[i]);
    if (c) return c;
  }
  return 0;
}

static inline __attribute__((always_inline)) int vcmp_fast(V a, V b) {
#ifdef TLAC_NOFAST
  return vcmp(a, b);
#else
#ifdef TLAC_LAZY_FCN
  if (a == b) return VHASLAZY(a) ? vcmp(a, b) : 0;
#else
  if (a == b) return 0;
#endif
  uint32_t ka = a >> VKSHIFT, kb = b >> VKSHIFT;
  if (ka == kb) {
    if (ka == K_INT && !((a | b) & VINT_HEAP)) {
      int32_t x = (int32_t)((a & 0x07FFFFFFu) << 5) >> 5;
      int32_t y = (int32_t)((b & 0x07FFFFFFu) << 5) >> 5;
      return x < y ? -1 : 1;
    }
    if (ka == K_STR || ka == K_BOOL || (ka == K_MV && !mv_any_typed))
      return a < b ? -1 : 1;
  }
  return vcmp(a, b);
#endif
}

static int ovr(V v) { return VK(v) == K_LAZY && (VSUB(v) == L_NAT || VSUB(v) == L_INT || VSUB(v) == L_SEQ || VSUB(v) == L_ANY); }
#ifdef TLAC_ANY
static int is_any(V v) { return v != VNONE && VK(v) == K_LAZY && VSUB(v) == L_ANY; }
static int has_any(V v) {
  if (v == VNONE || v == VOOT) return 0;
  if (VRS(v)) {
    uint32_t n = VN(v), *p = rs_vals(v);
    for (uint32_t i = 0; i < n; i++) if (has_any(p[i])) return 1;
    return 0;
  }
  uint32_t k = VK(v), n, *d;
  if (k == K_LAZY && VSUB(v) == L_ANY) return 1;
  if (k != K_SET && k != K_FCN && k != K_LAZY) return 0;
  n = VN(v); d = VD(v);
  if (k == K_FCN) {
#ifdef TLAC_LAZY_FCN
    if (VLAZYF(v)) return 0;
#endif
    if (vp(v)[0] & F_REC) { d++; } else n *= 2;
  }
  for (uint32_t i = 0; i < n; i++) if (has_any(d[i])) return 1;
  return 0;
}
static void any_self(V v) { if (has_any(v)) tl_fail(75, "compare ANY"); }
#endif

#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
static __attribute__((noinline)) int vcmp_slow(V a, V b);
static __attribute__((noinline)) int vcmp_rs_tail(const uint32_t *xa, const uint32_t *xb, uint32_t i, uint32_t n) {
  for (; i < n; i++) {
    int c = vcmp_fast(xa[i], xb[i]);
    if (c) return c;
  }
  return 0;
}

int vcmp(V a, V b) {
  if (a == b) {
#ifdef TLAC_LAZY_FCN
    if (__builtin_expect((a & VT) != 0, 0) && VHASLAZY(a)) return vcmp_slow(a, b);
#endif
    return 0;
  }
  uint32_t ka = a >> VKSHIFT, kb = b >> VKSHIFT;
  if (__builtin_expect(ka == kb, 1)) {
    if (ka == K_RS) {
      const tl_rchunk *ca = rchunk(a), *cb = rchunk(b);
      uint32_t na = ca->n;
      const uint32_t *xa, *xb;
      if (ca == cb) {
        const uint32_t *base = tl_heap + ca->off;
        xa = base + (uint64_t)(a & RMASK) * na;
        xb = base + (uint64_t)(b & RMASK) * na;
      } else {
        uint32_t nb = cb->n;
        if (na != nb) return na < nb ? -1 : 1;
        if (ca->shape != cb->shape) return vcmp_slow(a, b);
        const uint32_t *h = tl_heap;
        xa = h + ca->off + (uint64_t)(a & RMASK) * na;
        xb = h + cb->off + (uint64_t)(b & RMASK) * na;
      }
      for (uint32_t i = 0; i < na; i++) {
        V va = xa[i], vb = xb[i];
        if (va == vb) continue;
        uint32_t kva = va >> VKSHIFT, kvb = vb >> VKSHIFT;
        if (kva == kvb) {
          if (kva == K_STR || kva == K_BOOL || (kva == K_MV && !mv_any_typed))
            return va < vb ? -1 : 1;
          if (kva == K_INT && !((va | vb) & VINT_HEAP)) {
            int32_t x = (int32_t)((va & 0x07FFFFFFu) << 5) >> 5;
            int32_t y = (int32_t)((vb & 0x07FFFFFFu) << 5) >> 5;
            return x < y ? -1 : 1;
          }
        }
        return vcmp_rs_tail(xa, xb, i, na);
      }
      return 0;
    }
    if (ka == K_STR || ka == K_BOOL || (ka == K_MV && !mv_any_typed))
      return a < b ? -1 : 1;
    if (ka == K_INT && !((a | b) & VINT_HEAP)) {
      int32_t x = (int32_t)((a & 0x07FFFFFFu) << 5) >> 5;
      int32_t y = (int32_t)((b & 0x07FFFFFFu) << 5) >> 5;
      return x < y ? -1 : 1;
    }
  }
  return vcmp_slow(a, b);
}

static __attribute__((noinline)) int vcmp_slow(V a, V b) {
#else
int vcmp(V a, V b) {
#endif
#ifdef TLAC_NOFAST
  uint32_t ka = VK(a), kb = VK(b);
#else
#ifdef TLAC_ANY
  if (a == b) {
#ifdef TLAC_LAZY_FCN
    if (VHASLAZY(a)) goto force_cmp;
#endif
    any_self(a); return 0;
  }
#elif defined(TLAC_LAZY_FCN)
  if (a == b && !VHASLAZY(a)) return 0;
#else
  if (a == b) return 0;
#endif
#if defined(TLAC_ANY) && defined(TLAC_LAZY_FCN)
force_cmp:;
#endif
  uint32_t ka = VK(a), kb = VK(b);
#endif
#ifdef TLAC_LAZY_FCN
  if (__builtin_expect(tl_any_lazy && ((a | b) & VT) != 0, 0)) { TL_FORCE_LAZY(a); TL_FORCE_LAZY(b); }
#endif
  if (__builtin_expect(ka == K_LAZY || kb == K_LAZY, 0)) {
    if ((ka == K_LAZY && VSUB(a) == L_ANY) || (kb == K_LAZY && VSUB(b) == L_ANY)) {
      if (ka == K_MV || kb == K_MV) { mv_check(a, b); return ka == K_MV ? -1 : 1; }
      tl_fail(75, "compare");
    }
#ifdef TLAC_NOFAST
    if (ka == K_LAZY) { a = v_norm(a); ka = VK(a); }
    if (kb == K_LAZY) { b = v_norm(b); kb = VK(b); }
#else
#ifdef TLAC_LAZY_FCN
    if (ka == K_LAZY) { a = v_norm(a); ka = VK(a); if (a == b && !VHASLAZY(a)) return 0; }
    if (kb == K_LAZY) { b = v_norm(b); kb = VK(b); if (a == b && !VHASLAZY(a)) return 0; }
#else
    if (ka == K_LAZY) { a = v_norm(a); ka = VK(a); if (a == b) return 0; }
    if (kb == K_LAZY) { b = v_norm(b); kb = VK(b); if (a == b) return 0; }
#endif
#endif
  }
  if (ka != kb) {
    if (ka == K_MV || kb == K_MV) mv_check(a, b);
    if (ka == K_MV) return -1;
    if (kb == K_MV) return 1;
    if (kb == K_STR && is_tup(a)) return ts_str(a, b, 0);
    tl_fail(75, "compare");
  }
  switch (ka) {
  case K_MV: { if (mv_any_typed) mv_check(a, b); uint32_t x = a & VIDX, y = b & VIDX; return x < y ? -1 : x > y; }
  case K_BOOL: return (int)a - (int)b;
  case K_INT: { int64_t x = ival(a), y = ival(b); return x < y ? -1 : x > y; }
  case K_STR: { uint32_t x = a & VIDX, y = b & VIDX; return x < y ? -1 : x > y; }
  case K_SET: {
    uint32_t na = VN(a), nb = VN(b);
    if (na != nb) return na < nb ? -1 : 1;
    for (uint32_t i = 0; i < na; i++) { int c = vcmp(VD(a)[i], VD(b)[i]); if (c) return c; }
    return 0;
  }
  case K_FCN: {
#ifndef TLAC_NOFAST
    int ra = VRS(a), rb = VRS(b);
    if (ra && rb) {
      const tl_rchunk *ca = rchunk(a), *cb = rchunk(b);
      uint32_t na = ca->n, nb = cb->n;
      if (na != nb) return na < nb ? -1 : 1;
      uint32_t *xa = tl_heap + ca->off + (uint64_t)(a & RMASK) * na;
      uint32_t *xb = tl_heap + cb->off + (uint64_t)(b & RMASK) * nb;
      if (ca->shape == cb->shape) {
        for (uint32_t i = 0; i < na; i++) { int c = vcmp_fast(xa[i], xb[i]); if (c) return c; }
        return 0;
      }
      uint32_t *ka = VD(ca->shape), *kb = VD(cb->shape);
      for (uint32_t i = 0; i < na; i++) {
        if (ka[i] != kb[i]) return ka[i] < kb[i] ? -1 : 1;
        int c = vcmp_fast(xa[i], xb[i]); if (c) return c;
      }
      return 0;
    }
    if (!ra && !rb) {
      uint32_t *ea = vp(a), *eb = vp(b);
      uint32_t fa = ea[0], fb = eb[0];
      if ((fa & fb) & F_SEQ) {
        uint32_t na = ea[1], nb = eb[1];
        if (na != nb) return na < nb ? -1 : 1;
        uint32_t *xa = ea + 4 + na, *xb = eb + 4 + nb;
        for (uint32_t i = 0; i < na; i++) { int c = vcmp_fast(xa[i], xb[i]); if (c) return c; }
        return 0;
      }
      if ((fa & fb) & F_REC) {
        uint32_t na = ea[1], nb = eb[1];
        if (na != nb) return na < nb ? -1 : 1;
        uint32_t *xa = ea + 5, *xb = eb + 5;
        if (ea[4] == eb[4]) {
          for (uint32_t i = 0; i < na; i++) { int c = vcmp_fast(xa[i], xb[i]); if (c) return c; }
          return 0;
        }
        uint32_t *ka = VD(ea[4]), *kb = VD(eb[4]);
        for (uint32_t i = 0; i < na; i++) {
          if (ka[i] != kb[i]) return ka[i] < kb[i] ? -1 : 1;
          int c = vcmp_fast(xa[i], xb[i]); if (c) return c;
        }
        return 0;
      }
    } else {
      uint32_t *ea = ra ? NULL : vp(a), *eb = rb ? NULL : vp(b);
      if ((ra || (ea[0] & F_REC)) && (rb || (eb[0] & F_REC))) {
        uint32_t na, nb;
        V sa, sb;
        uint32_t *xa, *xb;
        if (ra) { const tl_rchunk *ca = rchunk(a); na = ca->n; sa = ca->shape; xa = tl_heap + ca->off + (uint64_t)(a & RMASK) * na; }
        else { na = ea[1]; sa = ea[4]; xa = ea + 5; }
        if (rb) { const tl_rchunk *cb = rchunk(b); nb = cb->n; sb = cb->shape; xb = tl_heap + cb->off + (uint64_t)(b & RMASK) * nb; }
        else { nb = eb[1]; sb = eb[4]; xb = eb + 5; }
        if (na != nb) return na < nb ? -1 : 1;
        if (sa == sb) {
          for (uint32_t i = 0; i < na; i++) { int c = vcmp_fast(xa[i], xb[i]); if (c) return c; }
          return 0;
        }
        uint32_t *ka = VD(sa), *kb = VD(sb);
        for (uint32_t i = 0; i < na; i++) {
          if (ka[i] != kb[i]) return ka[i] < kb[i] ? -1 : 1;
          int c = vcmp_fast(xa[i], xb[i]); if (c) return c;
        }
        return 0;
      }
    }
#endif
    uint32_t na = VN(a), nb = VN(b);
    int ca = fcls(a), cb = fcls(b);
    if (ca != cb && !(ca == RC_FD && cb == RC_REC)) {
      if (ca == RC_REC) { if (cb == RC_TUP && nb == 0) return na != 0; tl_fail(75, "compare"); }
      if (na != nb) return na < nb ? -1 : 1;
      if (cb == RC_REC) tl_fail(75, "compare");
      return fcmp_cls(a, b, ca);
    }
    if (na != nb) return na < nb ? -1 : 1;
    uint32_t *ka = fkeys(a), *kb = fkeys(b), *xa = fvals(a), *xb = fvals(b);
    for (uint32_t i = 0; i < na; i++) {
      int c = vcmp(ka[i], kb[i]); if (c) return c;
      c = vcmp(xa[i], xb[i]); if (c) return c;
    }
    return 0;
  }
  }
  return 0;
}

static int teq_f(V a, V b, int ca) {
  uint32_t na = VN(a), nb = VN(b);
  int cb = fcls(b);
  if (ca == cb) {
    if (na != nb) return 0;
    uint32_t *xa = fvals(a), *xb = fvals(b);
    if (ca == RC_TUP || (ca == RC_REC && rec_shape(a) == rec_shape(b))) {
      for (uint32_t i = 0; i < na; i++) if (!veq(xa[i], xb[i])) return 0;
      return 1;
    }
    uint32_t *ka = fkeys(a), *kb = fkeys(b);
    if (ca == RC_REC) {
      for (uint32_t i = 0; i < na; i++) if (ka[i] != kb[i] || !veq(xa[i], xb[i])) return 0;
      return 1;
    }
    for (uint32_t i = 0; i < na; i++) if (!veq(ka[i], kb[i]) || !veq(xa[i], xb[i])) return 0;
    return 1;
  }
  if (ca == RC_REC) {
    if (cb == RC_TUP && nb == 0) return 0;
    tl_fail(75, "equality");
  }
  if (na != nb) return 0;
  uint32_t *k = ca == RC_TUP ? fkeys(b) : fkeys(a), *xa = fvals(a), *xb = fvals(b);
  if (cb == RC_REC && ca == RC_FD) {
    uint32_t *kb = fkeys(b);
    for (uint32_t i = 0; i < na; i++) if (!veq(k[i], kb[i]) || !veq(xa[i], xb[i])) return 0;
    return 1;
  }
  for (uint32_t i = 0; i < na; i++) {
    if (VK(k[i]) != K_INT) tl_fail(75, "equality");
    if (ival(k[i]) != (int64_t)i + 1 || !veq(xa[i], xb[i])) return 0;
  }
  return 1;
}

static int teq_s(V a, V b) {
  if (VN(a) != VN(b)) return 0;
  for (uint32_t i = 0; i < VN(a); i++) if (!veq(VD(a)[i], VD(b)[i])) return 0;
  return 1;
}

int veq_fr(V a, V b) {
  TL_FORCE_LAZY(a); TL_FORCE_LAZY(b);
  if (VK(a) != K_FCN) return veq(a, b);
  if (VK(b) == K_LAZY) b = v_norm(b);
  if (VK(b) == K_MV) return veq(a, b);
  if (VK(b) != K_FCN) tl_fail(75, "equality");
#ifdef TLAC_LAZY_FCN
  return (a == b && !VHASLAZY(a)) || teq_f(a, b, RC_FD);
#else
  return a == b || teq_f(a, b, RC_FD);
#endif
}
int veq_slow(V a, V b) {
  TL_FORCE_LAZY(a); TL_FORCE_LAZY(b);
#ifdef TLAC_ANY
  if (a == b) {
#ifdef TLAC_LAZY_FCN
    if (VHASLAZY(a)) goto force_eq;
#endif
    any_self(a); return 1;
  }
#elif defined(TLAC_LAZY_FCN)
  if (a == b && !VHASLAZY(a)) return 1;
#else
  if (a == b) return 1;
#endif
#if defined(TLAC_ANY) && defined(TLAC_LAZY_FCN)
force_eq:;
#endif
  if (a == VNONE || b == VNONE) return 0;
  if (VK(a) == K_SET && VK(b) == K_LAZY && !is_fin(b)) tl_fail(75, "equality");
  if (ovr(a) && !ovr(b)) {
    if (VK(b) == K_MV) { mv_check(a, b); return 0; }
    tl_fail(75, "equality");
  }
  if ((VK(a) == K_LAZY && VSUB(a) == L_ANY) || (VK(b) == K_LAZY && VSUB(b) == L_ANY)) {
    if (VK(a) == K_MV || VK(b) == K_MV) { mv_check(a, b); return 0; }
    tl_fail(75, "equality");
  }
  if (VK(a) == K_LAZY) a = v_norm(a);
  if (VK(b) == K_LAZY) b = v_norm(b);
#ifdef TLAC_LAZY_FCN
  if (a == b && !VHASLAZY(a)) return 1;
#else
  if (a == b) return 1;
#endif
  uint32_t ka = VK(a), kb = VK(b);
  if (ka == K_FCN && kb == K_FCN) return teq_f(a, b, fcls(a));
  if (ka == K_SET && kb == K_SET) return teq_s(a, b);
  if ((a | b) & VT) return vcmp(a, b) == 0;
  if (ka != kb) {
    if (ka == K_MV || kb == K_MV) { mv_check(a, b); return 0; }
    if (kb == K_STR && is_tup(a)) return ts_str(a, b, 1);
    tl_fail(75, "equality");
  }
  if (ka == K_MV && mv_any_typed) mv_check(a, b);
  return 0;
}

static int cmp_qs(const void *x, const void *y) { return vcmp(*(const V *)x, *(const V *)y); }

V mk_set_sorted(V *e, size_t n) { TLC(TLC_SETMK); return n == 0 ? VEMPTY_SET : mkv(K_SET, (uint32_t)n, e); }

static int set_mixed(const V *e, size_t n) {
  uint32_t k = K_MV;
  int cls = -1, tmv = 0;
  for (size_t i = 0; i < n; i++) {
    uint32_t ki = VK(e[i]);
    if (ki == K_MV) { tmv |= mv_any_typed && mv_type(e[i]); continue; }
    if (k == K_MV) k = ki;
    else if (ki != k) return 1;
    if (ki == K_FCN) {
#ifdef TLAC_LAZY_FCN
      if (VLAZYF(e[i])) continue;
#endif
      int c = fcls(e[i]);
      if (c == RC_TUP && VN(e[i]) == 0) continue;
      if (cls < 0) cls = c;
      else if (c != cls) return 1;
    }
  }
  return tmv && k != K_MV;
}

V mk_set(V *e, size_t n) {
  TLC(TLC_SETMK);
  if (n == 0) return VEMPTY_SET;
  for (size_t i = 0; i < n; i++) if (VK(e[i]) == K_LAZY) e[i] = EL_NORM(e[i]);
#ifdef TLAC_ANY
  for (size_t i = 0; i < n && n > 1; i++) if (is_any(e[i])) { vcmp(e[i], e[i == 0]); break; }
#endif
  if (n > 1 && set_mixed(e, n)) return mk_lazy(L_ENUM, e, n);
#ifdef TLAC_LAZY_FCN
  if (n > 1) {
    int any_lz = 0;
    for (size_t i = 0; i < n; i++) if (VLAZYF(e[i])) { e[i] = fcn_force(e[i]); any_lz = 1; }
    if (any_lz && set_mixed(e, n)) return mk_lazy(L_ENUM, e, n);
  }
#endif
  int sorted = 1;
  for (size_t i = 1; i < n; i++) if (vcmp(e[i], e[i - 1]) <= 0) { sorted = 0; break; }
  if (!sorted) {
    qsort(e, n, sizeof(V), cmp_qs);
    size_t m = 0;
    for (size_t i = 0; i < n; i++) if (m == 0 || vcmp(e[m - 1], e[i]) != 0) e[m++] = e[i];
    n = m;
  }
  return mkv(K_SET, (uint32_t)n, e);
}

static __thread V *qs_keys;
static int cmp_idx(const void *x, const void *y) { return vcmp(qs_keys[*(const uint32_t *)x], qs_keys[*(const uint32_t *)y]); }

static V mk_rec_f(V shape, const V *v, size_t n, uint32_t fflag) {
  int use_ta = tl_transient;
#ifdef TLAC_LAZY_FCN
  if (!use_ta && __builtin_expect(tl_any_lazy, 0)) for (size_t i = 0; i < n; i++) if (v[i] & VT) { use_ta = 1; break; }
#endif
  if (use_ta) {
#ifndef TLAC_NOFAST
    if (!fflag && !(shape & VT) && n <= 16) {
      int any_t = 0;
      for (size_t i = 0; i < n; i++) if (v[i] & VT) { any_t = 1; break; }
      if (!any_t) {
        uint64_t h = hstep(hstep(0x123456789abcdef0ull, ((uint64_t)(K_FCN | F_REC) << 32) | (uint32_t)n), shape);
        size_t i = 0;
        for (; i + 1 < n; i += 2) h = hstep(h, (uint64_t)v[i] | ((uint64_t)v[i + 1] << 32));
        if (i < n) h = hstep(h, v[i]);
        h = fmix64(h);
        rc_ent *ce = &rcache[h & 255u];
        if (ce->id && ce->h == h && VRS(ce->id)) {
          const tl_rchunk *c = rchunk(ce->id);
          if (c->n == n && c->shape == shape) {
            const uint32_t *rv = rs_vals(ce->id);
            size_t j = 0;
            while (j < n && rv[j] == v[j]) j++;
            if (j == n) { TLC(TLC_IHIT); return ce->id; }
          }
        }
      }
    }
#endif
    TLC(TLC_TRANS);
    uint64_t words = (5 + n + 3) & ~3ull;
    if (tl_ta_top + words > TA_PIN_BASE) tl_fail(75 | TL_LOCAL, "transient arena full: one expansion built more than 4 GiB of intermediate values");
    uint32_t *e = tl_ta + tl_ta_top;
    uint32_t hl = 0;
#ifdef TLAC_LAZY_FCN
    if (__builtin_expect(tl_any_lazy, 0)) for (size_t i = 0; i < n; i++) if (VHASLAZY(v[i])) { hl = F_HAS_LAZY; break; }
#endif
    e[0] = K_FCN | F_REC | fflag | hl; e[1] = (uint32_t)n; e[2] = 0; e[3] = 0;
    e[4] = shape;
    memcpy(e + 5, v, n * sizeof(V));
    V id = VT | (K_FCN << VKSHIFT) | (V)(tl_ta_top >> 2);
    tl_ta_top += words;
    TL_CHECK_HAS_LAZY(id);
    return id;
  }
  size_t m = tmp_mark();
  V *p = tmp_alloc(n + 1);
  p[0] = shape;
  memcpy(p + 1, v, n * sizeof(V));
  V r = intern(K_FCN | F_REC | fflag, (uint32_t)n, p);
  tmp_release(m);
  return r;
}

static V mk_rec(V shape, const V *v, size_t n) { return mk_rec_f(shape, v, n, 0u); }

V mk_rec_shape(const V *k, size_t n) { return intern(K_SET, (uint32_t)n, k); }

V mk_rec_v(V shape, V *v, size_t n) {
  TLC(TLC_FCNMK);
  for (size_t i = 0; i < n; i++) if (VK(v[i]) == K_LAZY) v[i] = EL_NORM(v[i]);
  return mk_rec(shape, v, n);
}

static V mk_fcn_sorted(V *k, V *v, size_t n) {
  TLC(TLC_FCNMK);
  if (n == 0) return VEMPTY_SEQ;
  int rec = n > 0;
  for (size_t i = 0; i < n && rec; i++) rec = VK(k[i]) == K_STR;
  if (rec) return mk_rec_f(intern(K_SET, (uint32_t)n, k), v, n, F_FCN);
  size_t m = tmp_mark();
  V *p = tmp_alloc(2 * n);
  int seq = 1;
  for (size_t i = 0; i < n; i++) {
    p[i] = k[i]; p[n + i] = v[i];
    if (seq && !(VK(k[i]) == K_INT && ival(k[i]) == (int64_t)i + 1)) seq = 0;
  }
  V r = mkv(K_FCN | (seq ? F_SEQ : 0), (uint32_t)n, p);
  tmp_release(m);
  return r;
}

static V mk_rec_sorted(V *k, V *v, size_t n) {
  TLC(TLC_FCNMK);
  if (n == 0) return VEMPTY_SEQ;
  int rec = 1;
  for (size_t i = 0; i < n && rec; i++) rec = VK(k[i]) == K_STR;
  if (rec) return mk_rec(intern(K_SET, (uint32_t)n, k), v, n);
  return mk_fcn_sorted(k, v, n);
}

V mk_rec_kv(V *k, V *v, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (VK(k[i]) == K_LAZY) k[i] = EL_NORM(k[i]);
    if (VK(v[i]) == K_LAZY) v[i] = EL_NORM(v[i]);
  }
  int sorted = 1;
  for (size_t i = 1; i < n; i++) if (vcmp(k[i - 1], k[i]) >= 0) { sorted = 0; break; }
  if (sorted) return mk_rec_sorted(k, v, n);
  size_t m = tmp_mark();
  uint32_t *idx = (uint32_t *)tmp_alloc(n);
  V *k2 = tmp_alloc(n), *v2 = tmp_alloc(n);
  for (size_t i = 0; i < n; i++) idx[i] = (uint32_t)i;
  V *save = qs_keys;
  qs_keys = k;
  qsort(idx, n, sizeof(uint32_t), cmp_idx);
  qs_keys = save;
  size_t w = 0;
  for (size_t i = 0; i < n; i++) {
    if (w && vcmp(k2[w - 1], k[idx[i]]) == 0) { v2[w - 1] = v[idx[i]]; continue; }
    k2[w] = k[idx[i]]; v2[w] = v[idx[i]]; w++;
  }
  V r = mk_rec_sorted(k2, v2, w);
  tmp_release(m);
  return r;
}

V mk_fcn(V *k, V *v, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (VK(k[i]) == K_LAZY) k[i] = EL_NORM(k[i]);
    if (VK(v[i]) == K_LAZY) v[i] = EL_NORM(v[i]);
  }
  int sorted = 1;
  for (size_t i = 1; i < n; i++) if (vcmp(k[i - 1], k[i]) >= 0) { sorted = 0; break; }
  if (sorted) return mk_fcn_sorted(k, v, n);
  size_t m = tmp_mark();
  uint32_t *idx = (uint32_t *)tmp_alloc(n);
  V *k2 = tmp_alloc(n), *v2 = tmp_alloc(n);
  for (size_t i = 0; i < n; i++) idx[i] = (uint32_t)i;
  V *save = qs_keys;
  qs_keys = k;
  qsort(idx, n, sizeof(uint32_t), cmp_idx);
  qs_keys = save;
  size_t w = 0;
  for (size_t i = 0; i < n; i++) {
    if (w && vcmp(k2[w - 1], k[idx[i]]) == 0) { v2[w - 1] = v[idx[i]]; continue; }
    k2[w] = k[idx[i]]; v2[w] = v[idx[i]]; w++;
  }
  V r = mk_fcn_sorted(k2, v2, w);
  tmp_release(m);
  return r;
}

V mk_seq(V *v, size_t n) {
  TLC(TLC_FCNMK);
  if (n == 0) return VEMPTY_SEQ;
  for (size_t i = 0; i < n; i++) if (VK(v[i]) == K_LAZY) v[i] = EL_NORM(v[i]);
  int use_ta = tl_transient;
#ifdef TLAC_LAZY_FCN
  if (!use_ta && __builtin_expect(tl_any_lazy, 0)) for (size_t i = 0; i < n; i++) if (v[i] & VT) { use_ta = 1; break; }
#endif
  if (use_ta) {
    TLC(TLC_TRANS);
    uint64_t words = (4 + 2 * n + 3) & ~3ull;
    if (tl_ta_top + words > TA_PIN_BASE) tl_fail(75 | TL_LOCAL, "transient arena full: one expansion built more than 4 GiB of intermediate values");
    uint32_t *e = tl_ta + tl_ta_top;
    uint32_t hl = 0;
#ifdef TLAC_LAZY_FCN
    if (__builtin_expect(tl_any_lazy, 0)) for (size_t i = 0; i < n; i++) if (VHASLAZY(v[i])) { hl = F_HAS_LAZY; break; }
#endif
    e[0] = K_FCN | F_SEQ | hl; e[1] = (uint32_t)n; e[2] = 0; e[3] = 0;
    for (size_t i = 0; i < n; i++) e[4 + i] = v_int((int64_t)i + 1);
    memcpy(e + 4 + n, v, n * sizeof(V));
    V id = VT | (K_FCN << VKSHIFT) | (V)(tl_ta_top >> 2);
    tl_ta_top += words;
    TL_CHECK_HAS_LAZY(id);
    return id;
  }
  size_t m = tmp_mark();
  V *p = tmp_alloc(2 * n);
  for (size_t i = 0; i < n; i++) { p[i] = v_int((int64_t)i + 1); p[n + i] = v[i]; }
  V r = intern(K_FCN | F_SEQ, (uint32_t)n, p);
  tmp_release(m);
  return r;
}

V mk_lazy(uint32_t sub, V *a, size_t n) {
  TLC(TLC_SETMK);
  for (size_t i = 0; i < n; i++) if (a[i] & VT) return mkv(K_LAZY | (sub << 16), (uint32_t)n, a);
  return intern(K_LAZY | (sub << 16), (uint32_t)n, a);
}

V v_interval(int64_t lo, int64_t hi) {
  if (hi < lo) return mk_set_sorted(NULL, 0);
  uint64_t diff = (uint64_t)hi - (uint64_t)lo;
  if (diff >= ENUM_LIMIT) { V a[2] = {v_int(lo), v_int(hi)}; return mk_lazy(L_INTV, a, 2); }
  TLC(TLC_SETMK);
  size_t n = (size_t)(diff + 1), m = tmp_mark();
  V *e = tmp_alloc(n);
  for (size_t i = 0; i < n; i++) e[i] = v_int(lo + (int64_t)i);
  V r = intern(K_SET, (uint32_t)n, e);
  tmp_release(m);
  return r;
}

static void need_set(V s) {
  if (VK(s) != K_SET && VK(s) != K_LAZY) tl_fail(75, "not a set");
}

static V force_fcns(V d, V r, const V *keys, size_t nk, const V *ranges, int perkey) {
  uint64_t total = 1;
  for (size_t i = 0; i < nk; i++) {
    uint64_t c = VN(perkey ? ranges[i] : r);
    total *= c;
    if (total > ENUM_LIMIT) tl_fail(75, "overflow");
  }
  size_t m = tmp_mark();
  V *out = tmp_alloc(total ? total : 1);
  uint32_t *ix = (uint32_t *)tmp_alloc(nk + 1);
  V *vals = tmp_alloc(nk + 1);
  for (size_t i = 0; i < nk; i++) ix[i] = 0;
  int is_rcd = perkey && nk > 0 && VK(keys[0]) == K_STR;
  V rshape = is_rcd ? intern(K_SET, (uint32_t)nk, keys) : VNONE;
  for (uint64_t t = 0; t < total; t++) {
    for (size_t i = 0; i < nk; i++) vals[i] = VD(perkey ? ranges[i] : r)[ix[i]];
    out[t] = is_rcd ? mk_rec(rshape, vals, nk) : mk_fcn_sorted((V *)keys, vals, nk);
    for (size_t i = nk; i-- > 0;) {
      if (++ix[i] < VN(perkey ? ranges[i] : r)) break;
      ix[i] = 0;
    }
  }
  V res = mk_set_sorted(out, total);
  tmp_release(m);
  (void)d;
  return res;
}

typedef struct { uint64_t cap; _Atomic uint64_t slot[]; } ftab_t;
static _Atomic(ftab_t *) ftab;
static atomic_int flk;
static uint64_t fcnt;

static inline uint64_t fhash(V v) { return ((uint64_t)v * 0x9e3779b97f4a7c15ull) >> 20; }

static int ftab_find(ftab_t *tb, V v, V *r) {
  if (!tb) return 0;
  uint64_t key = (uint64_t)v + 1, j = fhash(v) & (tb->cap - 1);
  for (;;) {
    uint64_t x = atomic_load_explicit(&tb->slot[j], memory_order_acquire);
    if (!x) return 0;
    if ((x >> 32) == key) { *r = (V)x; return 1; }
    j = (j + 1) & (tb->cap - 1);
  }
}

static void ftab_put(V v, V r) {
  spin_lock(&flk);
  ftab_t *tb = atomic_load_explicit(&ftab, memory_order_relaxed);
  V q;
  if (!ftab_find(tb, v, &q)) {
    if (!tb || (fcnt + 1) * 2 > tb->cap) {
      uint64_t ocap = tb ? tb->cap : 0, ncap = ocap ? ocap * 2 : 1024;
      ftab_t *n = calloc(1, sizeof(ftab_t) + ncap * sizeof(uint64_t));
      if (!n) { perror("calloc"); exit(75); }
      n->cap = ncap;
      for (uint64_t i = 0; i < ocap; i++) {
        uint64_t x = atomic_load_explicit(&tb->slot[i], memory_order_relaxed);
        if (!x) continue;
        uint64_t j = fhash((V)((x >> 32) - 1)) & (ncap - 1);
        while (atomic_load_explicit(&n->slot[j], memory_order_relaxed)) j = (j + 1) & (ncap - 1);
        atomic_store_explicit(&n->slot[j], x, memory_order_relaxed);
      }
      atomic_store_explicit(&ftab, n, memory_order_release);
      if (tb) tl_retire(tb, sizeof(ftab_t) + ocap * sizeof(uint64_t));
      tb = n;
    }
    uint64_t j = fhash(v) & (tb->cap - 1);
    while (atomic_load_explicit(&tb->slot[j], memory_order_relaxed)) j = (j + 1) & (tb->cap - 1);
    atomic_store_explicit(&tb->slot[j], (((uint64_t)v + 1) << 32) | r, memory_order_release);
    fcnt++;
  }
  spin_unlock(&flk);
}

static V set_force_raw(V s);

V set_force_slow(V s) {
  need_set(s);
  if (VK(s) == K_SET) return s;
  if (s & VT) return set_force_raw(s);
#ifdef TLAC_NOFAST
  return set_force_raw(s);
#endif
  V r;
  if (ftab_find(atomic_load_explicit(&ftab, memory_order_acquire), s, &r)) return r;
  int sv = tl_transient;
  tl_transient = 0;
  r = set_force_raw(s);
  tl_transient = sv;
  ftab_put(s, r);
  return r;
}

static int vhash_is_empty(V v) {
  if (VK(v) == K_SET) return VN(v) == 0;
  if (VK(v) == K_LAZY && VSUB(v) == L_ENUM) return VN(v) == 0;
  return 0;
}

static int vhash_nonempty(V v) {
  if (VK(v) == K_SET) return VN(v) > 0;
  if (VK(v) != K_LAZY) return 0;
  uint32_t sub = VSUB(v), n = VN(v), *a = VD(v);
  switch (sub) {
  case L_ENUM: return n > 0;
  case L_INTV: return ival(a[0]) <= ival(a[1]);
  case L_NAT: case L_INT: case L_STRING: case L_ANY: case L_SEQ: case L_SUBSET:
    return 1;
  case L_CUP: return vhash_nonempty(a[0]) || vhash_nonempty(a[1]);
  case L_PROD:
    for (uint32_t i = 0; i < n; i++) if (!vhash_nonempty(a[i])) return 0;
    return 1;
  case L_RCDS: {
    uint32_t nf = n / 2;
    for (uint32_t i = 0; i < nf; i++) if (!vhash_nonempty(a[nf + i])) return 0;
    return 1;
  }
  case L_FCNS:
    return vhash_is_empty(a[0]) || vhash_nonempty(a[1]);
  default:
    return 0;
  }
}

static V force_subset_set(V b) {
  uint32_t nb = VN(b);
  if (nb > 28) tl_fail(75, "overflow");
  uint64_t total = 1ull << nb;
  size_t m = tmp_mark();
  V *out = tmp_alloc(total), *el = tmp_alloc(nb + 1);
  uint32_t *d = VD(b);
  uint32_t idx[32];
  uint64_t w = 0;
  out[w++] = VEMPTY_SET;
  for (uint32_t k = 1; k <= nb; k++) {
    for (uint32_t i = 0; i < k; i++) idx[i] = i;
    for (;;) {
      for (uint32_t i = 0; i < k; i++) el[i] = d[idx[i]];
      out[w++] = mk_set_sorted(el, k);
      uint32_t p = k;
      while (p > 0 && idx[p - 1] == nb - k + p - 1) p--;
      if (p == 0) break;
      idx[p - 1]++;
      for (uint32_t j = p; j < k; j++) idx[j] = idx[j - 1] + 1;
    }
  }
  V res = mk_set_sorted(out, w);
  tmp_release(m);
  return res;
}

static V force_prod_sets(const V *rs, uint32_t n) {
  size_t m = tmp_mark();
  V *keys = tmp_alloc(n);
  for (uint32_t i = 0; i < n; i++) keys[i] = v_int((int64_t)i + 1);
  V res = force_fcns(VNONE, VNONE, keys, n, rs, 1);
  tmp_release(m);
  return res;
}

static V force_rcds_sets(const V *keys, const V *rs, size_t nf) {
  return force_fcns(VNONE, VNONE, keys, nf, rs, 1);
}

static V force_fcns_sets(V d, V r) {
  return force_fcns(d, r, VD(d), VN(d), NULL, 0);
}

static int vcmp_safe(V a, V b, int *ok, int flz) {
  if (a == VNONE || b == VNONE || a == VOOT || b == VOOT) { *ok = 0; return 0; }
#ifdef TLAC_LAZY_FCN
  if (flz) {
    while (VLAZYT(a)) a = tl_lzt_force(a, 1);
    while (VLAZYT(b)) b = tl_lzt_force(b, 1);
  } else {
    if (VHASLAZY(a) || VHASLAZY(b)) { *ok = 0; return 0; }
  }
#else
  (void)flz;
#endif
#ifdef TLAC_ANY
  if (has_any(a) || has_any(b)) { *ok = 0; return 0; }
#endif
#if defined(TLAC_ANY) && defined(TLAC_LAZY_FCN)
  if (a == b && !VHASLAZY(a)) return 0;
#else
  if (a == b) return 0;
#endif
  uint32_t ka = VK(a), kb = VK(b);
  if (ka == K_LAZY || kb == K_LAZY) { *ok = 0; return 0; }
  if (ka != kb) {
    if (ka == K_MV || kb == K_MV) {
      if (mv_any_typed && ((ka == K_MV && mv_type(a)) || (kb == K_MV && mv_type(b)))) { *ok = 0; return 0; }
      return ka == K_MV ? -1 : 1;
    }
    *ok = 0;
    return 0;
  }
  switch (ka) {
  case K_MV: {
    if (mv_any_typed) {
      char ta = mv_type(a), tb = mv_type(b);
      if (ta && tb && ta != tb) { *ok = 0; return 0; }
    }
    uint32_t x = a & VIDX, y = b & VIDX;
    return x < y ? -1 : x > y ? 1 : 0;
  }
  case K_BOOL: return (int)a - (int)b;
  case K_INT: { int64_t x = ival(a), y = ival(b); return x < y ? -1 : x > y ? 1 : 0; }
  case K_STR: { uint32_t x = a & VIDX, y = b & VIDX; return x < y ? -1 : x > y ? 1 : 0; }
  case K_SET: {
    uint32_t na = VN(a), nb = VN(b);
    if (na != nb) return na < nb ? -1 : 1;
    for (uint32_t i = 0; i < na; i++) {
      int c = vcmp_safe(VD(a)[i], VD(b)[i], ok, flz);
      if (!*ok || c) return c;
    }
    return 0;
  }
  case K_FCN: {
#ifdef TLAC_LAZY_FCN
    if (flz) {
      while (VLAZYF(a) || VLAZYT(a)) {
        if (VLAZYT(a)) a = tl_lzt_force(a, 1);
        if (VLAZYF(a)) a = fcn_force(a);
      }
      while (VLAZYF(b) || VLAZYT(b)) {
        if (VLAZYT(b)) b = tl_lzt_force(b, 1);
        if (VLAZYF(b)) b = fcn_force(b);
      }
#ifdef TLAC_ANY
      if (has_any(a) || has_any(b)) { *ok = 0; return 0; }
      if (a == b && !VHASLAZY(a)) return 0;
#else
      if (a == b) return 0;
#endif
    }
#endif
    uint32_t na = VN(a), nb = VN(b);
    int ca = fcls(a), cb = fcls(b);
    if (ca != cb) {
      if (ca == RC_REC || cb == RC_REC) {
        if (ca == RC_REC && cb == RC_TUP && nb == 0) return na != 0 ? 1 : 0;
        if (cb == RC_REC && ca == RC_TUP && na == 0) return nb != 0 ? -1 : 0;
        *ok = 0;
        return 0;
      }
      if (na != nb) return na < nb ? -1 : 1;
      uint32_t *k = ca == RC_TUP ? fkeys(b) : fkeys(a), *xa = fvals(a), *xb = fvals(b);
      for (uint32_t i = 0; i < na; i++) {
        if (VK(k[i]) != K_INT) { *ok = 0; return 0; }
        int64_t d = ca == RC_TUP ? (int64_t)i + 1 - ival(k[i]) : ival(k[i]) - (int64_t)i - 1;
        if (d) return d < 0 ? -1 : 1;
        int c = vcmp_safe(xa[i], xb[i], ok, flz);
        if (!*ok || c) return c;
      }
      return 0;
    }
    if (na != nb) return na < nb ? -1 : 1;
    uint32_t *ka_p = fkeys(a), *kb_p = fkeys(b), *xa = fvals(a), *xb = fvals(b);
    for (uint32_t i = 0; i < na; i++) {
      int c = vcmp_safe(ka_p[i], kb_p[i], ok, flz);
      if (!*ok || c) return c;
      c = vcmp_safe(xa[i], xb[i], ok, flz);
      if (!*ok || c) return c;
    }
    return 0;
  }
  default:
    *ok = 0;
    return 0;
  }
}

static int set_mem_safe(V s, V e, int flz) {
  if (s == VNONE || e == VNONE || s == VOOT || e == VOOT) return -1;
#ifdef TLAC_LAZY_FCN
  if (flz) {
    while (VLAZYT(s)) s = tl_lzt_force(s, 1);
    while (VLAZYT(e)) e = tl_lzt_force(e, 1);
  } else {
    if (VHASLAZY(s) || VHASLAZY(e)) return -1;
  }
#else
  (void)flz;
#endif
#ifdef TLAC_ANY
  if (has_any(s) || has_any(e)) return -1;
#endif
  uint32_t ke = VK(e);
  if (ke == K_LAZY) return -1;
  if (VK(s) == K_SET) {
    uint32_t lo = 0, hi = VN(s), *d = VD(s);
    while (lo < hi) {
      uint32_t mid = (lo + hi) >> 1;
      int ok = 1;
      int c = vcmp_safe(e, d[mid], &ok, flz);
      if (!ok) return -1;
      if (c == 0) return 1;
      if (c < 0) hi = mid; else lo = mid + 1;
    }
    return 0;
  }
  if (VK(s) != K_LAZY) return -1;
  uint32_t sub = VSUB(s), *a = VD(s);
  switch (sub) {
  case L_NAT:
    if (ke == K_INT) return ival(e) >= 0;
    if (ke == K_MV && (!mv_any_typed || !mv_type(e))) return 0;
    return -1;
  case L_INT:
    if (ke == K_INT) return 1;
    if (ke == K_MV && (!mv_any_typed || !mv_type(e))) return 0;
    return -1;
  case L_STRING:
    if (ke == K_STR) return 1;
    if (ke == K_MV && (!mv_any_typed || !mv_type(e))) return 0;
    return -1;
  case L_INTV:
    if (ke == K_INT) return ival(e) >= ival(a[0]) && ival(e) <= ival(a[1]);
    if (ke == K_MV && (!mv_any_typed || !mv_type(e))) return 0;
    return -1;
  case L_SUBSET:
    if (ke != K_SET) return -1;
    for (uint32_t i = 0; i < VN(e); i++) {
      int r = set_mem_safe(a[0], VD(e)[i], flz);
      if (r <= 0) return r;
    }
    return 1;
  case L_CUP: {
    int r0 = set_mem_safe(a[0], e, flz);
    if (r0 != 0) return r0;
    return set_mem_safe(a[1], e, flz);
  }
  case L_CAP: {
    int r0 = set_mem_safe(a[0], e, flz);
    if (r0 <= 0) return r0;
    return set_mem_safe(a[1], e, flz);
  }
  case L_DIFF: {
    int r0 = set_mem_safe(a[0], e, flz);
    if (r0 <= 0) return r0;
    int r1 = set_mem_safe(a[1], e, flz);
    if (r1 < 0) return -1;
    return !r1;
  }
  default:
    return -1;
  }
}

static V try_force_cap(V v, uint64_t cap, int flz) {
  if (v == VNONE || v == VOOT) return VNONE;
#ifdef TLAC_ANY
  if (has_any(v)) return VNONE;
#endif
  if (VK(v) == K_SET) return v;
  if (VK(v) != K_LAZY) return VNONE;
  uint32_t sub = VSUB(v), n = VN(v), *a = VD(v);
  switch (sub) {
  case L_ENUM:
    return n == 0 ? VEMPTY_SET : VNONE;
  case L_INTV: {
    int64_t lo = ival(a[0]), hi = ival(a[1]);
    if (hi < lo) return VEMPTY_SET;
    return VNONE;
  }
  case L_SUBSET: {
    if (cap == 0) return VNONE;
    uint32_t max_nb = 0;
    while (max_nb < 20u && (1ull << (max_nb + 1u)) <= cap) max_nb++;
    V b = try_force_cap(a[0], max_nb, flz);
    if (b == VNONE || VK(b) != K_SET) return VNONE;
    uint32_t nb = VN(b);
    if (nb > max_nb) return VNONE;
    return force_subset_set(b);
  }
  case L_PROD: {
    for (uint32_t i = 0; i < n; i++) if (vhash_is_empty(a[i])) return VEMPTY_SET;
    size_t m = tmp_mark();
    V *rs = tmp_alloc(n);
    uint64_t tot = 1;
    int all_fin = 1;
    for (uint32_t i = 0; i < n; i++) {
      V fi = try_force_cap(a[i], cap, flz);
      if (fi == VNONE || VK(fi) != K_SET) {
        all_fin = 0;
      } else {
        uint32_t c = VN(fi);
        if (c == 0) { tmp_release(m); return VEMPTY_SET; }
        rs[i] = fi;
        if (c > cap || tot > cap / c) tot = cap + 1;
        else tot *= c;
      }
    }
    if (!all_fin || tot > cap) { tmp_release(m); return VNONE; }
    V res = force_prod_sets(rs, n);
    tmp_release(m);
    return res;
  }
  case L_RCDS: {
    uint32_t nf = n / 2;
    for (uint32_t i = 0; i < nf; i++) if (vhash_is_empty(a[nf + i])) return VEMPTY_SET;
    size_t m = tmp_mark();
    V *rs = tmp_alloc(nf);
    uint64_t tot = 1;
    int all_fin = 1;
    for (uint32_t i = 0; i < nf; i++) {
      V fi = try_force_cap(a[nf + i], cap, flz);
      if (fi == VNONE || VK(fi) != K_SET) {
        all_fin = 0;
      } else {
        uint32_t c = VN(fi);
        if (c == 0) { tmp_release(m); return VEMPTY_SET; }
        rs[i] = fi;
        if (c > cap || tot > cap / c) tot = cap + 1;
        else tot *= c;
      }
    }
    if (!all_fin || tot > cap) { tmp_release(m); return VNONE; }
    V res = force_rcds_sets(a, rs, nf);
    tmp_release(m);
    return res;
  }
  case L_FCNS: {
    if (vhash_is_empty(a[0])) return force_fcns_sets(VEMPTY_SET, VEMPTY_SET);
    if (vhash_is_empty(a[1]) && vhash_nonempty(a[0])) return VEMPTY_SET;
    V r = VNONE;
    if (vhash_nonempty(a[0])) {
      r = try_force_cap(a[1], cap, flz);
      if (r != VNONE && VK(r) == K_SET && VN(r) == 0) return VEMPTY_SET;
    }
    V d = try_force_cap(a[0], cap, flz);
    if (d != VNONE && VK(d) == K_SET && VN(d) == 0)
      return force_fcns_sets(VEMPTY_SET, VEMPTY_SET);
    if (r == VNONE) r = try_force_cap(a[1], cap, flz);
    if (r != VNONE && VK(r) == K_SET && VN(r) == 0 &&
        ((d != VNONE && VK(d) == K_SET && VN(d) > 0) || vhash_nonempty(a[0])))
      return VEMPTY_SET;
    if (d == VNONE || VK(d) != K_SET || r == VNONE || VK(r) != K_SET) return VNONE;
    uint32_t nd = VN(d), nr = VN(r);
    if (nr == 0) return VEMPTY_SET;
    if (nd > cap) return VNONE;
    uint64_t tot = 1;
    for (uint32_t i = 0; i < nd; i++) {
      if (nr > cap || tot > cap / nr) return VNONE;
      tot *= nr;
    }
    return force_fcns_sets(d, r);
  }
  case L_CUP: {
    V x = try_force_cap(a[0], cap, flz);
    if (x == VNONE || VK(x) != K_SET || VN(x) > cap) return VNONE;
    V y = try_force_cap(a[1], cap, flz);
    if (y == VNONE || VK(y) != K_SET || VN(y) > cap) return VNONE;
    uint32_t nx = VN(x), ny = VN(y);
    if (nx == 0) return y;
    if (ny == 0) return x;
    size_t m = tmp_mark(), w = 0;
    V *o = tmp_alloc((size_t)nx + (size_t)ny);
    uint32_t *dx = VD(x), *dy = VD(y), i = 0, j = 0;
    int ok = 1;
    while (i < nx && j < ny) {
      int c = vcmp_safe(dx[i], dy[j], &ok, flz);
      if (!ok) { tmp_release(m); return VNONE; }
      if (c < 0) o[w++] = dx[i++];
      else if (c > 0) o[w++] = dy[j++];
      else { o[w++] = dx[i++]; j++; }
      if (w > cap) { tmp_release(m); return VNONE; }
    }
    while (i < nx) { if (w >= cap) { tmp_release(m); return VNONE; } o[w++] = dx[i++]; }
    while (j < ny) { if (w >= cap) { tmp_release(m); return VNONE; } o[w++] = dy[j++]; }
#ifdef TLAC_LAZY_FCN
    if (flz) {
      size_t nfcn = 0;
      for (size_t k = 0; k < w; k++)
        if (VK(o[k]) == K_FCN && (VLAZYF(o[k]) || VN(o[k]) > 0)) nfcn++;
      if (nfcn >= 2)
        for (size_t k = 0; k < w; k++)
          if (VLAZYF(o[k])) o[k] = fcn_force(o[k]);
    }
#endif
    if (set_mixed(o, w)) { tmp_release(m); return VNONE; }
    if (mv_any_typed) {
      char tmv = 0;
      int non_mv = 0;
      for (size_t k = 0; k < w; k++) {
        if (VK(o[k]) == K_MV) {
          char tk = mv_type(o[k]);
          if (tk) {
            if ((tmv && tmv != tk) || non_mv) { tmp_release(m); return VNONE; }
            tmv = tk;
          }
        } else {
          if (tmv) { tmp_release(m); return VNONE; }
          non_mv = 1;
        }
      }
    }
    V res = mk_set_sorted(o, w);
    tmp_release(m);
    return res;
  }
  case L_DIFF: {
    V x = try_force_cap(a[0], cap, flz);
    if (x == VNONE || VK(x) != K_SET || VN(x) > cap) return VNONE;
    uint32_t nx = VN(x);
    if (nx == 0) return VEMPTY_SET;
    uint32_t *dx = VD(x);
    V y = try_force_cap(a[1], cap, flz);
    if (y != VNONE && VK(y) == K_SET && VN(y) <= cap) {
      uint32_t ny = VN(y);
      if (ny == 0) return x;
      size_t m = tmp_mark(), w = 0;
      V *o = tmp_alloc(nx);
      uint32_t *dy = VD(y), i = 0, j = 0;
      int ok = 1;
      while (i < nx && j < ny) {
        int c = vcmp_safe(dx[i], dy[j], &ok, flz);
        if (!ok) { tmp_release(m); return VNONE; }
        if (c < 0) o[w++] = dx[i++];
        else if (c > 0) j++;
        else { i++; j++; }
      }
      while (i < nx) o[w++] = dx[i++];
      V res = w == nx ? x : mk_set_sorted(o, w);
      tmp_release(m);
      return res;
    }
    size_t m = tmp_mark(), w = 0;
    V *o = tmp_alloc(nx);
    for (uint32_t i = 0; i < nx; i++) {
      int r = set_mem_safe(a[1], dx[i], flz);
      if (r < 0) { tmp_release(m); return VNONE; }
      if (r == 0) o[w++] = dx[i];
    }
    V res = w == nx ? x : mk_set_sorted(o, w);
    tmp_release(m);
    return res;
  }
  case L_CAP: {
    V x = try_force_cap(a[0], cap, flz);
    int hx = (x != VNONE && VK(x) == K_SET && VN(x) <= cap);
    if (hx && VN(x) == 0) return VEMPTY_SET;
    V y = try_force_cap(a[1], cap, flz);
    int hy = (y != VNONE && VK(y) == K_SET && VN(y) <= cap);
    if (hy && VN(y) == 0) return VEMPTY_SET;
    if (hx && hy) {
      uint32_t nx = VN(x), ny = VN(y);
      if (nx == 0 || ny == 0) return VEMPTY_SET;
      size_t m = tmp_mark(), w = 0;
      V *o = tmp_alloc(nx < ny ? nx : ny);
      uint32_t *dx = VD(x), *dy = VD(y), i = 0, j = 0;
      int ok = 1;
      while (i < nx && j < ny) {
        int c = vcmp_safe(dx[i], dy[j], &ok, flz);
        if (!ok) { tmp_release(m); return VNONE; }
        if (c < 0) i++;
        else if (c > 0) j++;
        else { o[w++] = dx[i++]; j++; }
      }
      V res = w == nx ? x : w == ny ? y : mk_set_sorted(o, w);
      tmp_release(m);
      return res;
    }
    if (hx || hy) {
      V s = hx ? x : y, other = hx ? a[1] : a[0];
      uint32_t ns = VN(s);
      if (ns == 0) return VEMPTY_SET;
      size_t m = tmp_mark(), w = 0;
      V *o = tmp_alloc(ns);
      uint32_t *ds = VD(s);
      for (uint32_t i = 0; i < ns; i++) {
        int r = set_mem_safe(other, ds[i], flz);
        if (r < 0) { tmp_release(m); return VNONE; }
        if (r == 1) o[w++] = ds[i];
      }
      V res = w == ns ? s : mk_set_sorted(o, w);
      tmp_release(m);
      return res;
    }
    return VNONE;
  }
  default:
    return VNONE;
  }
}

static V set_force_raw(V s) {
  uint32_t n = VN(s);
  V a[8];
  for (uint32_t i = 0; i < n && i < 8; i++) a[i] = VD(s)[i];
  switch (VSUB(s)) {
  case L_FCNS: {
    if (vhash_is_empty(a[0])) return force_fcns_sets(VEMPTY_SET, VEMPTY_SET);
    if (vhash_is_empty(a[1]) && vhash_nonempty(a[0])) return VEMPTY_SET;
    V r = VNONE;
    if (VK(a[0]) != K_SET && vhash_nonempty(a[0])) {
      V fr = try_force_cap(a[1], 4096u, 0);
#ifdef TLAC_LAZY_FCN
      if (fr == VNONE && VHASLAZY(a[1])) fr = try_force_cap(a[1], 4096u, 1);
#endif
      if (fr != VNONE && VK(fr) == K_SET) {
        if (VN(fr) == 0) return VEMPTY_SET;
        r = fr;
      } else if (!can_enum(a[0]) && can_enum(a[1])) {
        r = set_force(a[1]);
        if (VN(r) == 0) return VEMPTY_SET;
      }
    }
    V d = set_force(a[0]);
    if (VN(d) == 0) return force_fcns_sets(VEMPTY_SET, VEMPTY_SET);
    if (r == VNONE) r = set_force(a[1]);
    return force_fcns_sets(d, r);
  }
  case L_RCDS: {
    size_t nf = n / 2;
    for (size_t i = 0; i < nf; i++) if (vhash_is_empty(VD(s)[nf + i])) return VEMPTY_SET;
    size_t m = tmp_mark();
    V *keys = tmp_alloc(nf), *rs = tmp_alloc(nf);
    for (size_t i = 0; i < nf; i++) {
      keys[i] = VD(s)[i];
      V fi = VD(s)[nf + i];
      V f = VK(fi) == K_SET ? fi : try_force_cap(fi, 4096u, 0);
      if (f != VNONE && VK(f) == K_SET) {
        if (VN(f) == 0) { tmp_release(m); return VEMPTY_SET; }
        rs[i] = f;
      } else {
        rs[i] = VNONE;
      }
    }
#ifdef TLAC_LAZY_FCN
    for (int fin = 1; fin >= 0; fin--) {
      for (size_t i = 0; i < nf; i++) {
        if (rs[i] != VNONE) continue;
        V fi = VD(s)[nf + i];
        if (!VHASLAZY(fi) || (fin ? !can_enum(fi) : can_enum(fi))) continue;
        V f = try_force_cap(fi, 4096u, 1);
        if (f != VNONE && VK(f) == K_SET) {
          if (VN(f) == 0) { tmp_release(m); return VEMPTY_SET; }
          rs[i] = f;
        }
      }
    }
#endif
    for (int fin = 1; fin >= 0; fin--) {
      for (size_t i = 0; i < nf; i++) {
        if (rs[i] != VNONE) continue;
        V fi = VD(s)[nf + i];
        if (fin && !can_enum(fi)) continue;
        rs[i] = set_force(fi);
        if (VN(rs[i]) == 0) { tmp_release(m); return VEMPTY_SET; }
      }
    }
    V res = force_rcds_sets(keys, rs, nf);
    tmp_release(m);
    return res;
  }
  case L_PROD: {
    for (uint32_t i = 0; i < n; i++) if (vhash_is_empty(VD(s)[i])) return VEMPTY_SET;
    size_t m = tmp_mark();
    V *rs = tmp_alloc(n);
    for (uint32_t i = 0; i < n; i++) {
      V fi = VD(s)[i];
      V f = VK(fi) == K_SET ? fi : try_force_cap(fi, 4096u, 0);
      if (f != VNONE && VK(f) == K_SET) {
        if (VN(f) == 0) { tmp_release(m); return VEMPTY_SET; }
        rs[i] = f;
      } else {
        rs[i] = VNONE;
      }
    }
#ifdef TLAC_LAZY_FCN
    for (int fin = 1; fin >= 0; fin--) {
      for (uint32_t i = 0; i < n; i++) {
        if (rs[i] != VNONE) continue;
        V fi = VD(s)[i];
        if (!VHASLAZY(fi) || (fin ? !can_enum(fi) : can_enum(fi))) continue;
        V f = try_force_cap(fi, 4096u, 1);
        if (f != VNONE && VK(f) == K_SET) {
          if (VN(f) == 0) { tmp_release(m); return VEMPTY_SET; }
          rs[i] = f;
        }
      }
    }
#endif
    for (int fin = 1; fin >= 0; fin--) {
      for (uint32_t i = 0; i < n; i++) {
        if (rs[i] != VNONE) continue;
        V fi = VD(s)[i];
        if (fin && !can_enum(fi)) continue;
        rs[i] = set_force(fi);
        if (VN(rs[i]) == 0) { tmp_release(m); return VEMPTY_SET; }
      }
    }
    V res = force_prod_sets(rs, n);
    tmp_release(m);
    return res;
  }
  case L_SUBSET: {
    if (!can_enum(a[0]) && (VK(a[0]) != K_LAZY || ovr(a[0]))) tl_fail(75, "non-enumerable");
    V b = set_force(a[0]);
    return force_subset_set(b);
  }
  case L_CUP: return set_union(set_force(a[0]), set_force(a[1]));
  case L_DIFF: return set_diff(set_force(a[0]), a[1]);
  case L_CAP: {
    if (VK(a[0]) == K_SET && (VN(a[0]) <= 4096u || VK(a[1]) != K_LAZY)) return set_inter(a[0], a[1]);
    if (VK(a[1]) == K_SET && (VN(a[1]) <= 4096u || VK(a[0]) != K_LAZY)) return set_inter(a[1], a[0]);
    V f0 = try_force_cap(a[0], 4096u, 0);
    if (f0 != VNONE && VK(f0) == K_SET && VN(f0) <= 4096u) return set_inter(f0, a[1]);
    V f1 = try_force_cap(a[1], 4096u, 0);
    if (f1 != VNONE && VK(f1) == K_SET && VN(f1) <= 4096u) return set_inter(f1, a[0]);
#ifdef TLAC_LAZY_FCN
    for (int fin = 1; fin >= 0; fin--) {
      for (int k = 0; k < 2; k++) {
        if (!VHASLAZY(a[k]) || (fin ? !can_enum(a[k]) : can_enum(a[k]))) continue;
        V fk = try_force_cap(a[k], 4096u, 1);
        if (fk != VNONE && VK(fk) == K_SET && VN(fk) <= 4096u) return set_inter(fk, a[1 - k]);
      }
    }
#endif
    if (VK(a[0]) == K_SET) return set_inter(a[0], a[1]);
    if (VK(a[1]) == K_SET) return set_inter(a[1], a[0]);
    if (can_enum(a[0]) && !(VK(a[0]) == K_LAZY && VSUB(a[0]) == L_INTV)) return set_inter(set_force(a[0]), a[1]);
    if (can_enum(a[1]) && !(VK(a[1]) == K_LAZY && VSUB(a[1]) == L_INTV)) return set_inter(set_force(a[1]), a[0]);
    tl_fail(75, "non-enumerable");
  }
  case L_ENUM: {
    size_t m = tmp_mark(), c = 1;
    V *o = tmp_alloc(n);
    o[0] = VD(s)[0];
    TL_FORCE_LAZY(o[0]);
    for (uint32_t i = 1; i < n; i++) {
      V x = VD(s)[i];
      TL_FORCE_LAZY(x);
      int cmp = 0;
      size_t idx = 0, lo = 0, hi = c;
      while (lo < hi) {
        idx = (lo + hi) >> 1;
        cmp = vcmp(x, o[idx]);
        if (cmp == 0) break;
        if (cmp < 0) hi = idx; else lo = idx + 1;
      }
      if (cmp == 0) continue;
      if (cmp > 0) idx++;
      memmove(o + idx + 1, o + idx, (c - idx) * sizeof(V));
      o[idx] = x;
      c++;
    }
    V r = mk_set_sorted(o, c);
    tmp_release(m);
    return r;
  }
  default: tl_fail(75, "non-enumerable");
  }
}

#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
#if defined(TLAC_SIMD_AVX512) || defined(TLAC_SIMD_AVX2)
#define TLAC_SIMD_MAX 64u
#else
#define TLAC_SIMD_MAX 16u
#endif

static inline __attribute__((always_inline)) uint32_t simd_kmask(V x) {
  uint32_t xk = x >> VKSHIFT;
  if (xk == K_STR || xk == K_BOOL || (xk == K_MV && !mv_any_typed)) return 0xF0000000u;
  if ((x >> 27) == (K_INT << 1)) return 0xF8000000u;
  return 0u;
}

static inline __attribute__((always_inline)) int simd_scan_eq(const V *d, uint32_t n, V x) {
  uint32_t i = 0;
#if defined(TLAC_SIMD_AVX512)
  if (n >= 16) {
    __m512i vx = _mm512_set1_epi32((int)x);
    for (; i + 16 <= n; i += 16) {
      __mmask16 m = _mm512_cmpeq_epi32_mask(_mm512_loadu_si512((const void *)(d + i)), vx);
      if (m) return (int)(i + (uint32_t)__builtin_ctz(m));
    }
  }
  if (i + 8 <= n) {
    __m256i vx = _mm256_set1_epi32((int)x);
    __mmask8 m = _mm256_cmpeq_epi32_mask(_mm256_loadu_si256((const __m256i *)(d + i)), vx);
    if (m) return (int)(i + (uint32_t)__builtin_ctz(m));
    i += 8;
  }
  if (i + 4 <= n) {
    __m128i vx = _mm_set1_epi32((int)x);
    __mmask8 m = _mm_cmpeq_epi32_mask(_mm_loadu_si128((const __m128i *)(d + i)), vx);
    if (m) return (int)(i + (uint32_t)__builtin_ctz(m));
    i += 4;
  }
#elif defined(TLAC_SIMD_AVX2)
  if (n >= 8) {
    __m256i vx = _mm256_set1_epi32((int)x);
    for (; i + 8 <= n; i += 8) {
      uint32_t m = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi32(_mm256_loadu_si256((const __m256i *)(d + i)), vx));
      if (m) return (int)(i + ((uint32_t)__builtin_ctz(m) >> 2));
    }
  }
  if (i + 4 <= n) {
    __m128i vx = _mm_set1_epi32((int)x);
    uint32_t m = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi32(_mm_loadu_si128((const __m128i *)(d + i)), vx));
    if (m) return (int)(i + ((uint32_t)__builtin_ctz(m) >> 2));
    i += 4;
  }
#endif
  for (; i < n; i++) if (d[i] == x) return (int)i;
  return -2;
}

static inline __attribute__((always_inline)) int simd_scan_scalar(const V *d, uint32_t n, V x, uint32_t kmask) {
  uint32_t i = 0, sdiff = 0;
#if defined(TLAC_SIMD_AVX512)
  if (n >= 16) {
    __m512i vx = _mm512_set1_epi32((int)x), diff = _mm512_setzero_si512();
    for (; i + 16 <= n; i += 16) {
      __m512i v = _mm512_loadu_si512((const void *)(d + i));
      __mmask16 m = _mm512_cmpeq_epi32_mask(v, vx);
      if (m) return (int)(i + (uint32_t)__builtin_ctz(m));
      diff = _mm512_or_si512(diff, _mm512_xor_si512(v, vx));
    }
    if (_mm512_test_epi32_mask(diff, _mm512_set1_epi32((int)kmask))) sdiff = kmask;
  }
  if (i + 8 <= n) {
    __m256i vx = _mm256_set1_epi32((int)x);
    __m256i v = _mm256_loadu_si256((const __m256i *)(d + i));
    __mmask8 m = _mm256_cmpeq_epi32_mask(v, vx);
    if (m) return (int)(i + (uint32_t)__builtin_ctz(m));
    if (_mm256_test_epi32_mask(_mm256_xor_si256(v, vx), _mm256_set1_epi32((int)kmask))) sdiff = kmask;
    i += 8;
  }
  if (i + 4 <= n) {
    __m128i vx = _mm_set1_epi32((int)x);
    __m128i v = _mm_loadu_si128((const __m128i *)(d + i));
    __mmask8 m = _mm_cmpeq_epi32_mask(v, vx);
    if (m) return (int)(i + (uint32_t)__builtin_ctz(m));
    if (_mm_test_epi32_mask(_mm_xor_si128(v, vx), _mm_set1_epi32((int)kmask))) sdiff = kmask;
    i += 4;
  }
#elif defined(TLAC_SIMD_AVX2)
  if (n >= 8) {
    __m256i vx = _mm256_set1_epi32((int)x), diff = _mm256_setzero_si256();
    for (; i + 8 <= n; i += 8) {
      __m256i v = _mm256_loadu_si256((const __m256i *)(d + i));
      uint32_t m = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi32(v, vx));
      if (m) return (int)(i + ((uint32_t)__builtin_ctz(m) >> 2));
      diff = _mm256_or_si256(diff, _mm256_xor_si256(v, vx));
    }
    if (!_mm256_testz_si256(diff, _mm256_set1_epi32((int)kmask))) sdiff = kmask;
  }
  if (i + 4 <= n) {
    __m128i vx = _mm_set1_epi32((int)x);
    __m128i v = _mm_loadu_si128((const __m128i *)(d + i));
    uint32_t m = (uint32_t)_mm_movemask_epi8(_mm_cmpeq_epi32(v, vx));
    if (m) return (int)(i + ((uint32_t)__builtin_ctz(m) >> 2));
    if (!_mm_testz_si128(_mm_xor_si128(v, vx), _mm_set1_epi32((int)kmask))) sdiff = kmask;
    i += 4;
  }
#endif
  for (; i < n; i++) {
    V v = d[i];
    if (v == x) return (int)i;
    sdiff |= v ^ x;
  }
  return (sdiff & kmask) == 0 ? -1 : -2;
}

static inline __attribute__((always_inline)) int simd_find_v(const V *d, uint32_t n, V x) {
  uint32_t km = simd_kmask(x);
  return km ? simd_scan_scalar(d, n, x, km) : simd_scan_eq(d, n, x);
}
#endif

static int fcn_find(V f, V x, uint32_t *pos) {
  TL_ASSERT_NOT_LAZY(f);
#ifdef TLAC_NOFAST
  uint32_t n = VN(f);
  if (n == 0 || (VSEQ(f) && VK(x) != K_INT)) return 0;
  {
    uint32_t *d = fkeys(f), lo = 0, hi = n;
    while (lo < hi) {
      uint32_t mid = (lo + hi) / 2;
      int c = vcmp(d[mid], x);
      if (c == 0) { *pos = mid; return 1; }
      if (c < 0) lo = mid + 1; else hi = mid;
    }
    return 0;
  }
#else
  uint32_t kx = VK(x);
  if (VRS(f)) {
    const tl_rchunk *c = rchunk(f);
    uint32_t n = c->n;
    if (n == 0) return 0;
    uint32_t *d = VD(c->shape);
    if (kx == K_STR) {
#ifndef TLAC_ANY
      if (n <= TLAC_SIMD_MAX) {
        int r = simd_scan_eq(d, n, x);
        if (r >= 0) { *pos = (uint32_t)r; return 1; }
        return 0;
      }
#else
      if (n <= 8) {
        for (uint32_t i = 0; i < n; i++) if (d[i] == x) { *pos = i; return 1; }
        return 0;
      }
#endif
      uint32_t lo = 0, hi = n;
      while (lo < hi) {
        uint32_t mid = (lo + hi) >> 1;
        V dm = d[mid];
        if (dm == x) { *pos = mid; return 1; }
        if (dm < x) lo = mid + 1; else hi = mid;
      }
      return 0;
    }
    uint32_t lo = 0, hi = n;
    while (lo < hi) {
      uint32_t mid = (lo + hi) >> 1;
      int c2 = vcmp(d[mid], x);
      if (c2 == 0) { *pos = mid; return 1; }
      if (c2 < 0) lo = mid + 1; else hi = mid;
    }
    return 0;
  }
  uint32_t *e = vp(f);
  uint32_t f0 = e[0], n = e[1];
  if (n == 0) return 0;
  if (f0 & F_SEQ) {
    if (kx != K_INT) return 0;
    int64_t i = ival(x);
    if (i >= 1 && i <= (int64_t)n) { *pos = (uint32_t)(i - 1); return 1; }
    return 0;
  }
  if (f0 & F_REC) {
    uint32_t *d = VD(e[4]);
    if (kx == K_STR) {
#ifndef TLAC_ANY
      if (n <= TLAC_SIMD_MAX) {
        int r = simd_scan_eq(d, n, x);
        if (r >= 0) { *pos = (uint32_t)r; return 1; }
        return 0;
      }
#else
      if (n <= 8) {
        for (uint32_t i = 0; i < n; i++) if (d[i] == x) { *pos = i; return 1; }
        return 0;
      }
#endif
      uint32_t lo = 0, hi = n;
      while (lo < hi) {
        uint32_t mid = (lo + hi) >> 1;
        V dm = d[mid];
        if (dm == x) { *pos = mid; return 1; }
        if (dm < x) lo = mid + 1; else hi = mid;
      }
      return 0;
    }
    uint32_t lo = 0, hi = n;
    while (lo < hi) {
      uint32_t mid = (lo + hi) >> 1;
      int c = vcmp(d[mid], x);
      if (c == 0) { *pos = mid; return 1; }
      if (c < 0) lo = mid + 1; else hi = mid;
    }
    return 0;
  }
  uint32_t *d = e + 4;
#ifndef TLAC_ANY
  {
#ifdef TLAC_LAZY_FCN
    int xhl = VHASLAZY(x);
#else
    const int xhl = 0;
#endif
    if (n <= TLAC_SIMD_MAX && !xhl && ((f & VT) || !(x & VT))) {
      int r = simd_find_v(d, n, x);
      if (r >= 0) { *pos = (uint32_t)r; return 1; }
      if (r == -1) return 0;
    }
  }
#else
  if (n <= 8 && ((kx == K_MV && !mv_any_typed) || kx == K_STR || kx == K_BOOL)) {
    uint32_t sdiff = 0;
    for (uint32_t i = 0; i < n; i++) {
      if (d[i] == x) { *pos = i; return 1; }
      sdiff |= d[i] ^ x;
    }
    if ((sdiff & 0xF0000000u) == 0) return 0;
  }
#endif
  if (kx == K_MV && !mv_any_typed) {
    uint32_t lo = 0, hi = n;
    while (lo < hi) {
      uint32_t mid = (lo + hi) / 2;
      V dm = d[mid];
      if (dm == x) { *pos = mid; return 1; }
      if (VK(dm) == K_MV && dm < x) lo = mid + 1; else hi = mid;
    }
    return 0;
  }
  if (kx == K_FCN && !VRS(x)) {
    uint32_t *ex = vp(x);
    if (ex[0] & F_SEQ) {
      uint32_t nx = ex[1], *xv = ex + 4 + nx;
      if (nx == 2 && (xv[0] >> 27) == (K_INT << 1) && (xv[1] >> 27) == (K_INT << 1)) {
        int32_t x0 = (int32_t)((xv[0] & 0x07FFFFFFu) << 5) >> 5;
        int32_t x1 = (int32_t)((xv[1] & 0x07FFFFFFu) << 5) >> 5;
        uint32_t lo = 0, hi = n;
        while (lo < hi) {
          uint32_t mid = (lo + hi) >> 1;
          V dm = d[mid];
          if (dm == x) { *pos = mid; return 1; }
          int c;
          if (!VRS(dm) && ((dm >> VKSHIFT) & 7u) == K_FCN) {
            uint32_t *em = vp(dm);
            if ((em[0] & F_SEQ) && em[1] == 2 && (em[6] >> 27) == (K_INT << 1) && (em[7] >> 27) == (K_INT << 1)) {
              int32_t m0 = (int32_t)((em[6] & 0x07FFFFFFu) << 5) >> 5;
              if (m0 != x0) c = m0 < x0 ? -1 : 1;
              else {
                int32_t m1 = (int32_t)((em[7] & 0x07FFFFFFu) << 5) >> 5;
                c = m1 < x1 ? -1 : m1 > x1 ? 1 : 0;
              }
            } else c = vcmp(dm, x);
          } else c = vcmp(dm, x);
          if (c == 0) { *pos = mid; return 1; }
          if (c < 0) lo = mid + 1; else hi = mid;
        }
        return 0;
      }
      uint32_t lo = 0, hi = n;
#ifdef TLAC_LAZY_FCN
      int xhl = VHASLAZY(x);
#endif
      while (lo < hi) {
        uint32_t mid = (lo + hi) >> 1;
        V dm = d[mid];
#ifdef TLAC_LAZY_FCN
        if (dm == x && !xhl) { *pos = mid; return 1; }
#else
        if (dm == x) { *pos = mid; return 1; }
#endif
        int c;
        if (!VRS(dm) && VK(dm) == K_FCN) {
          uint32_t *em = vp(dm);
          if (em[0] & F_SEQ) {
            uint32_t nm = em[1];
            if (nm != nx) c = nm < nx ? -1 : 1;
            else {
              uint32_t *mv = em + 4 + nm;
              c = 0;
              for (uint32_t i = 0; i < nx; i++) { c = vcmp_fast(mv[i], xv[i]); if (c) break; }
            }
          } else c = vcmp(dm, x);
        } else c = vcmp(dm, x);
        if (c == 0) { *pos = mid; return 1; }
        if (c < 0) lo = mid + 1; else hi = mid;
      }
      return 0;
    }
  }
  uint32_t lo = 0, hi = n;
#ifdef TLAC_LAZY_FCN
  int xhl = VHASLAZY(x);
#endif
  while (lo < hi) {
    uint32_t mid = (lo + hi) / 2;
    V dm = d[mid];
#ifdef TLAC_LAZY_FCN
    if (dm == x && !xhl) { *pos = mid; return 1; }
#else
    if (dm == x) { *pos = mid; return 1; }
#endif
    int c = vcmp_fast(dm, x);
    if (c == 0) { *pos = mid; return 1; }
    if (c < 0) lo = mid + 1; else hi = mid;
  }
  return 0;
#endif
}

#define MCAP 4096u
#define MWIN 16384u

V *tl_memo_slot(tl_mc *c, int n, const V *k) {
  if (c->off) return NULL;
  if (++c->look >= MWIN) {
    if (!c->keep && c->hit * 2 < MWIN) c->keep = 1;
    if (c->hit * 8 < MWIN) {
      c->off = 1;
      return NULL;
    }
    c->look = c->hit = 0;
  }
  for (int i = 0; i < n; i++) if ((k[i] & VT) || k[i] == VNONE) return NULL;
  if (!c->t) {
    c->cap = MCAP;
    if (!(c->t = calloc((size_t)c->cap * (size_t)(n + 1), sizeof(V)))) { perror("calloc"); exit(75); }
  }
  return c->t + (size_t)(tl_mhash(n, k) & (c->cap - 1)) * (size_t)(n + 1);
}

static int set_mem_e(V s, V x);
static __thread tl_mc sm_mc;

#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
static __attribute__((noinline)) int set_mem_memo(V s, V x) {
  V key[2] = {s, x}, *e;
  V r = tl_memo_get(&sm_mc, 2, key, &e);
  if (r != VNONE) return (int)r;
  int b = set_mem_e(s, x);
  tl_memo_put(&sm_mc, e, 2, key, (V)b);
  return b;
}
#endif

static int set_mem_kset_bsearch(V s, V x);

int set_mem(V s, V x) {
  if (__builtin_expect(VK(x) == K_LAZY, 0)) {
    if (VK(s) == K_LAZY && VSUB(s) == L_ANY) return 1;
#ifdef TLAC_ANY
    if (is_any(x) && VK(s) == K_SET) {
      for (uint32_t i = 0; i < VN(s); i++) if (veq(VD(s)[i], x)) return 1;
      return 0;
    }
#endif
    x = v_norm(x);
  }
#ifdef TLAC_NOFAST
  return set_mem_e(s, x);
#elif !defined(TLAC_ANY)
  uint32_t k = VK(s);
  if (k == K_SET) {
    uint32_t *se = vp(s), n = se[1];
    if (n <= TLAC_SIMD_MAX) {
      if (n == 0) { TLC(TLC_SETMEM); return 0; }
#ifdef TLAC_LAZY_FCN
      int xhl = VHASLAZY(x);
#else
      const int xhl = 0;
#endif
      if (!xhl && ((s & VT) || !(x & VT))) {
        int r = simd_find_v(se + 4, n, x);
        if (r >= 0) { TLC(TLC_SETMEM); return 1; }
        if (r == -1) { TLC(TLC_SETMEM); return 0; }
        return set_mem_kset_bsearch(s, x);
      }
      return set_mem_kset_bsearch(s, x);
    }
    uint32_t kx = VK(x);
    if (!((s | x) & VT) && (kx == K_FCN || kx == K_SET)) return set_mem_memo(s, x);
    return set_mem_e(s, x);
  }
  if (!((s | x) & VT) && k == K_LAZY && (VSUB(s) <= L_SUBSET || VSUB(s) == L_PROD || VSUB(s) == L_CUP))
    return set_mem_memo(s, x);
  return set_mem_e(s, x);
#else
  uint32_t k = VK(s), kx = VK(x);
  if (!((s | x) & VT) && ((k == K_LAZY && (VSUB(s) <= L_SUBSET || VSUB(s) == L_PROD || VSUB(s) == L_CUP)) || (k == K_SET && (kx == K_FCN || kx == K_SET)))) {
    V key[2] = {s, x}, *e;
    V r = tl_memo_get(&sm_mc, 2, key, &e);
    if (r != VNONE) return (int)r;
    int b = set_mem_e(s, x);
    tl_memo_put(&sm_mc, e, 2, key, (V)b);
    return b;
  }
  return set_mem_e(s, x);
#endif
}

int set_mem_v(V s, V x) {
  if (VK(s) != K_SET) return set_mem(s, x);
  if (VK(x) == K_LAZY) x = v_norm(x);
  uint32_t hi = VN(s), *d = VD(s);
#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
  if (hi == 0) { TLC(TLC_SETMEM); return 0; }
#ifdef TLAC_LAZY_FCN
  int xhl_v = VHASLAZY(x);
#else
  const int xhl_v = 0;
#endif
  if (hi <= TLAC_SIMD_MAX && !xhl_v && ((s & VT) || !(x & VT))) {
    TLC(TLC_SETMEM);
    int r = simd_find_v(d, hi, x);
    if (r >= 0) return 1;
    if (r == -1) return 0;
    uint32_t lo = 0, xk = x >> VKSHIFT;
    int fast = (xk == K_STR || (xk == K_MV && !mv_any_typed) || xk == K_BOOL), fasti = (x >> 27) == (K_INT << 1);
    int32_t xi = fasti ? ((int32_t)((x & 0x07FFFFFFu) << 5) >> 5) : 0;
    while (lo < hi) {
      uint32_t mid = (lo + hi) >> 1;
      V dm = d[mid];
      int c = dm == x ? 0 : fast && (dm >> VKSHIFT) == xk ? (dm < x ? -1 : 1) : fasti && (dm >> 27) == (K_INT << 1) ? (((int32_t)((dm & 0x07FFFFFFu) << 5) >> 5) < xi ? -1 : 1) : -vcmp(x, dm);
      if (c == 0) return 1;
      if (c < 0) lo = mid + 1; else hi = mid;
    }
    return 0;
  }
#endif
  V key[2] = {s, x}, *e = NULL;
#ifndef TLAC_NOFAST
  uint32_t kx = VK(x);
  if (kx == K_FCN || kx == K_SET) {
    V r = tl_memo_get(&sm_mc, 2, key, &e);
    if (r != VNONE) return (int)r;
  }
#endif
  TLC(TLC_SETMEM);
  uint32_t lo = 0, xk = x >> VKSHIFT;
  int fast = (xk == K_STR || (xk == K_MV && !mv_any_typed) || xk == K_BOOL), fasti = (x >> 27) == (K_INT << 1), b = 0;
  int32_t xi = fasti ? ((int32_t)((x & 0x07FFFFFFu) << 5) >> 5) : 0;
#ifdef TLAC_LAZY_FCN
  int xhl = VHASLAZY(x);
#endif
  while (lo < hi) {
    uint32_t mid = (lo + hi) >> 1;
    V dm = d[mid];
#ifdef TLAC_NOFAST
    (void)fast; (void)fasti; (void)xi;
#ifdef TLAC_LAZY_FCN
    (void)xhl;
#endif
    int c = -vcmp(x, dm);
#else
#ifdef TLAC_LAZY_FCN
    if (dm == x && !xhl) {
#ifdef TLAC_ANY
      any_self(x);
#endif
      b = 1; break;
    }
#else
    if (dm == x) {
#ifdef TLAC_ANY
      any_self(x);
#endif
      b = 1; break;
    }
#endif
    int c = fast && (dm >> VKSHIFT) == xk ? (dm < x ? -1 : 1) : fasti && (dm >> 27) == (K_INT << 1) ? (((int32_t)((dm & 0x07FFFFFFu) << 5) >> 5) < xi ? -1 : 1) : -vcmp(x, dm);
#endif
    if (c == 0) { b = 1; break; }
    if (c < 0) lo = mid + 1; else hi = mid;
  }
  if (e) tl_memo_put(&sm_mc, e, 2, key, (V)b);
  return b;
}

static void mem_kind(V s, V x, V dm) {
  uint32_t kd = VK(dm), kx = VK(x);
#ifdef TLAC_LAZY_FCN
  if (kd == kx || kd == K_MV || kx == K_MV || kd == K_LAZY || kx == K_LAZY || (kd == K_STR && (is_tup(x) || VLAZYF(x))) || (kx == K_STR && (is_tup(dm) || VLAZYF(dm)))) return;
#else
  if (kd == kx || kd == K_MV || kx == K_MV || kd == K_LAZY || kx == K_LAZY || (kd == K_STR && is_tup(x)) || (kx == K_STR && is_tup(dm))) return;
#endif
  for (uint32_t i = 0; i < VN(s); i++) {
    V e = VD(s)[i];
    if (VK(e) == kx || VK(e) == K_MV) { if (veq(e, x)) return; continue; }
    tl_fail(75, "equality");
  }
}

#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
static inline int set_mem_all_kset(V rset, const V *xv, uint32_t nx) {
  uint32_t *e = vp(rset), rn = e[1], *rd = e + 4;
  uint32_t rt = rset & VT;
  if (rn == 0) return nx == 0 ? 1 : set_mem(rset, xv[0]);
  for (uint32_t i = 0; i < nx; i++) {
    V xi = xv[i];
    if (__builtin_expect(((xi >> VKSHIFT) & 7u) == K_LAZY, 0)) {
      if (!set_mem(rset, xi)) return 0;
      continue;
    }
#ifdef TLAC_LAZY_FCN
    int xhl = VHASLAZY(xi);
#else
    const int xhl = 0;
#endif
    if (__builtin_expect(!xhl && (rt || !(xi & VT)), 1)) {
      int r = simd_find_v(rd, rn, xi);
      if (r >= 0) { TLC(TLC_SETMEM); continue; }
      if (r == -1) { TLC(TLC_SETMEM); return 0; }
      if (!set_mem_kset_bsearch(rset, xi)) return 0;
      continue;
    }
    if (!set_mem_kset_bsearch(rset, xi)) return 0;
  }
  return 1;
}
#endif

static int set_mem_kset_bsearch(V s, V x) {
  TLC(TLC_SETMEM);
  uint32_t lo = 0, hi = VN(s);
  if (hi == 0) return 0;
  uint32_t *d = VD(s);
#ifdef TLAC_LAZY_FCN
  int xhl = VHASLAZY(x);
#endif
  uint32_t xk = x >> VKSHIFT;
  int fast = (xk == K_STR || (xk == K_MV && !mv_any_typed) || xk == K_BOOL);
  int fasti = (x >> 27) == (K_INT << 1);
  int32_t xi = fasti ? ((int32_t)((x & 0x07FFFFFFu) << 5) >> 5) : 0;
  while (lo < hi) {
    uint32_t mid = (lo + hi) >> 1;
    V dm = d[mid];
#ifdef TLAC_NOFAST
    (void)fast; (void)fasti; (void)xi;
#ifdef TLAC_LAZY_FCN
    (void)xhl;
#endif
    if (VK(dm) != VK(x)) mem_kind(s, x, dm);
    int c = -vcmp(x, dm);
#else
#ifdef TLAC_LAZY_FCN
    if (dm == x && !xhl) {
#ifdef TLAC_ANY
      any_self(x);
#endif
      return 1;
    }
#else
    if (dm == x) {
#ifdef TLAC_ANY
      any_self(x);
#endif
      return 1;
    }
#endif
    if (__builtin_expect((dm >> VKSHIFT) != xk, 0)) mem_kind(s, x, dm);
    int c = (__builtin_expect(fast && (dm >> VKSHIFT) == xk, 1)) ? (dm < x ? -1 : 1)
          : (__builtin_expect(fasti && (dm >> 27) == (K_INT << 1), 1)) ? (((int32_t)((dm & 0x07FFFFFFu) << 5) >> 5) < xi ? -1 : 1)
          : -vcmp(x, dm);
#endif
    if (c == 0) return 1;
    if (c < 0) lo = mid + 1; else hi = mid;
  }
  return 0;
}

static int set_mem_e(V s, V x) {
  if (VK(s) != K_SET && VK(s) != K_LAZY) { TLC(TLC_SETMEM); tl_fail(75, "membership"); }
  if (VK(s) == K_SET) {
    uint32_t hi = VN(s);
    if (hi == 0) { TLC(TLC_SETMEM); return 0; }
#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
    uint32_t *d = VD(s);
#ifdef TLAC_LAZY_FCN
    int xhl = VHASLAZY(x);
#else
    const int xhl = 0;
#endif
    if (hi <= TLAC_SIMD_MAX && !xhl && ((s & VT) || !(x & VT))) {
      int r = simd_find_v(d, hi, x);
      if (r >= 0) { TLC(TLC_SETMEM); return 1; }
      if (r == -1) { TLC(TLC_SETMEM); return 0; }
    }
#endif
    return set_mem_kset_bsearch(s, x);
  }
  TLC(TLC_SETMEM);
  uint32_t n = VN(s);
  uint32_t *a = VD(s);
  uint32_t xk = VK(x);
  switch (VSUB(s)) {
  case L_SEQ:
    TL_FORCE_LAZY(x);
    if (xk == K_STR) {
      const char *t = str_txt(x);
      for (size_t i = 0; t[i]; i++) if (!set_mem(a[0], tl_str_of(t + i, 1))) return 0;
      return 1;
    }
    if (xk != K_FCN || !(VSEQ(x) || VN(x) == 0)) {
      if (xk == K_MV) { if (mv_any_typed && mv_type(x)) tl_fail(75, "typed model value"); return 0; }
      tl_fail(255, "membership");
    }
    {
      uint32_t nx = VN(x), *xv = VD(x) + nx;
#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
      if (VK(a[0]) == K_SET && VN(a[0]) <= TLAC_SIMD_MAX) return set_mem_all_kset(a[0], xv, nx);
#endif
      for (uint32_t i = 0; i < nx; i++) if (!set_mem(a[0], xv[i])) return 0;
    }
    return 1;
  case L_FCNS: {
    if (xk != K_FCN) { if (xk == K_MV) { if (mv_any_typed && mv_type(x)) tl_fail(75, "typed model value"); return 0; } tl_fail(75, "membership"); }
    TL_FORCE_LAZY(x);
    uint32_t nx = VN(x);
    if (VK(a[0]) == K_SET) {
      if (nx != VN(a[0])) return 0;
#ifdef TLAC_NOFAST
      {
#else
      if (!is_rec(x) || rec_shape(x) != a[0]) {
#endif
        uint32_t *xk = fkeys(x), *dk = VD(a[0]);
        int tx = is_tup(x);
        for (uint32_t i = 0; i < nx; i++) if (!(tx ? veq(xk[i], dk[i]) : veq(dk[i], xk[i]))) return 0;
      }
    } else if (!veq(fcn_domain(x), a[0])) return 0;
    uint32_t *xv = fvals(x);
#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
    if (VK(a[1]) == K_SET && VN(a[1]) <= TLAC_SIMD_MAX) return set_mem_all_kset(a[1], xv, nx);
#endif
    for (uint32_t i = 0; i < nx; i++) if (!set_mem(a[1], xv[i])) return 0;
    return 1;
  }
  case L_RCDS: {
    uint32_t nf = n / 2;
    if (xk != K_FCN) { if (xk == K_MV) { if (mv_any_typed && mv_type(x)) tl_fail(75, "typed model value"); return 0; } tl_fail(75, "membership"); }
    TL_FORCE_LAZY(x);
    if (VN(x) == 0) return 0;
    if (!is_rec(x)) for (uint32_t i = 0; i < VN(x); i++) if (VK(fkeys(x)[i]) != K_STR) tl_fail(75, "membership");
    if (VN(x) != nf) return 0;
    uint32_t *xk = fkeys(x), *xv = fvals(x);
    for (uint32_t i = 0; i < nf; i++) {
      if (!veq(xk[i], a[i])) return 0;
      if (!set_mem(a[nf + i], xv[i])) return 0;
    }
    return 1;
  }
  case L_PROD:
    TL_FORCE_LAZY(x);
    if (xk != K_FCN || !(VSEQ(x) || VN(x) == 0)) { if (xk == K_MV) { if (mv_any_typed && mv_type(x)) tl_fail(75, "typed model value"); return 0; } tl_fail(75, "membership"); }
    if (VN(x) != n) return 0;
    for (uint32_t i = 0; i < n; i++) {
      V ai = a[i], xi = VD(x)[n + i];
      if (VK(ai) == K_LAZY && VSUB(ai) == L_INTV && VK(xi) == K_INT) {
        int64_t v = ival(xi);
        if (v < ival(VD(ai)[0]) || v > ival(VD(ai)[1])) return 0;
      } else if (!set_mem(ai, xi)) return 0;
    }
    return 1;
  case L_SUBSET:
    if (xk != K_SET) { if (xk == K_LAZY) return 0; tl_fail(75, "membership"); }
    {
      uint32_t nx = VN(x), *xd = VD(x);
#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
      if (VK(a[0]) == K_SET && VN(a[0]) <= TLAC_SIMD_MAX) return set_mem_all_kset(a[0], xd, nx);
#endif
      for (uint32_t i = 0; i < nx; i++) if (!set_mem(a[0], xd[i])) return 0;
    }
    return 1;
  case L_NAT: if (xk != K_INT) { if (xk == K_MV) { if (mv_any_typed && mv_type(x)) tl_fail(75, "typed model value"); return 0; } tl_fail(255, "membership"); } return ival(x) >= 0;
  case L_INT: if (xk != K_INT) { if (xk == K_MV) { if (mv_any_typed && mv_type(x)) tl_fail(75, "typed model value"); return 0; } tl_fail(255, "membership"); } return 1;
  case L_STRING: if (xk != K_STR) { if (xk == K_MV) { if (mv_any_typed && mv_type(x)) tl_fail(75, "typed model value"); return 0; } tl_fail(255, "membership"); } return 1;
  case L_ANY: return 1;
  case L_CUP: return set_mem(a[0], x) || set_mem(a[1], x);
  case L_DIFF: return set_mem(a[0], x) && !set_mem(a[1], x);
  case L_CAP: return set_mem(a[0], x) && set_mem(a[1], x);
  case L_INTV:
    if (xk != K_INT) {
      if (xk == K_MV) { if (mv_any_typed && mv_type(x)) tl_fail(75, "typed model value"); return 0; }
      tl_fail(75, "membership");
    }
    return ival(x) >= ival(a[0]) && ival(x) <= ival(a[1]);
  case L_ENUM: for (uint32_t i = 0; i < n; i++) if (veq(a[i], x)) return 1; return 0;
  }
  return 0;
}

int set_mem_n(V s, V x) {
  if (VK(x) == K_LAZY) x = v_norm(x);
  uint32_t lo = 0, hi = VN(s), *d = VD(s);
#if !defined(TLAC_NOFAST) && !defined(TLAC_ANY)
  if (hi == 0) return 0;
#ifdef TLAC_LAZY_FCN
  int xhl = VHASLAZY(x);
#else
  const int xhl = 0;
#endif
  if (hi <= TLAC_SIMD_MAX && !xhl && ((s & VT) || !(x & VT))) {
    int r = simd_find_v(d, hi, x);
    if (r >= 0) return 1;
    if (r == -1) return 0;
  }
#endif
  while (lo < hi) {
    uint32_t mid = (lo + hi) >> 1;
    int c = vcmp(x, d[mid]);
    if (c == 0) return 1;
    if (c < 0) hi = mid; else lo = mid + 1;
  }
  return 0;
}

int set_mem_u(V s, V x) {
  if (VK(x) == K_LAZY) x = v_norm(x);
  need_set(s);
  uint32_t n = VN(s), kx = VK(x);
  if (VK(s) != K_SET || n == 0 || kx == K_MV || (VK(VD(s)[0]) == kx && VK(VD(s)[n - 1]) == kx)) return set_mem(s, x);
  for (uint32_t i = 0; i < n; i++) if (veq(VD(s)[i], x)) return 1;
  return 0;
}

static int set_red(V s) { return VK(s) == K_SET || (VK(s) == K_LAZY && VSUB(s) == L_INTV); }
static int set_none(V s) { return VK(s) == K_SET ? VN(s) == 0 : ival(VD(s)[1]) < ival(VD(s)[0]); }
static int set_mem_k(V s, V x, int u) { return u ? set_mem_u(s, x) : set_mem(s, x); }

static int set_kind(V s, uint32_t k) { return VK(s) == K_SET && (VN(s) == 0 || (VK(VD(s)[0]) == k && VK(VD(s)[VN(s) - 1]) == k)); }

static int set_mem_eager(V a, V b, V x, int ua) {
  if (VK(x) == K_LAZY) x = v_norm(x);
  if (set_kind(a, VK(x)) && set_kind(b, VK(x))) return set_mem(a, x) || set_mem(b, x);
  V fa = v_norm(a), fb = v_norm(b);
  for (uint32_t i = 0; i < VN(fb); i++) set_mem_k(a, VD(fb)[i], ua);
  for (uint32_t i = 0; i < VN(fa); i++) if (veq(VD(fa)[i], x)) return 1;
  for (uint32_t i = 0; i < VN(fb); i++) if (!set_mem_k(a, VD(fb)[i], ua) && veq(VD(fb)[i], x)) return 1;
  return 0;
}

static int is_enum(V s) { return VK(s) == K_SET || (VK(s) == K_LAZY && VSUB(s) == L_ENUM); }

int set_mem_cup(V a, V b, V x, int ua, int ub) {
  need_set(a); need_set(b);
  if (is_enum(a) && is_enum(b) && (VK(a) == K_LAZY || VK(b) == K_LAZY)) return set_mem(set_union(a, b), x);
  if (set_red(a)) {
    if (set_none(a)) return set_mem_k(b, x, ub);
    if (set_red(b)) return set_mem_eager(a, b, x, ua);
    return set_mem_k(a, x, ua) || set_mem_k(b, x, ub);
  }
  if (set_red(b)) {
    if (set_none(b)) return set_mem_k(a, x, ua);
    return set_mem_k(b, x, ub) || set_mem_k(a, x, ua);
  }
  return set_mem_k(a, x, ua) || set_mem_k(b, x, ub);
}

static int is_fin(V s) {
  if (VK(s) != K_LAZY) return 1;
  uint32_t n = VN(s), *a = VD(s);
  switch (VSUB(s)) {
  case L_FCNS: return is_fin(a[0]) && is_fin(a[1]);
  case L_RCDS: for (uint32_t i = n / 2; i < n; i++) if (!is_fin(a[i])) return 0; return 1;
  case L_PROD: for (uint32_t i = 0; i < n; i++) if (!is_fin(a[i])) return 0; return 1;
  case L_SUBSET: case L_DIFF: return is_fin(a[0]);
  case L_CUP: return is_fin(a[0]) && is_fin(a[1]);
  case L_CAP: return is_fin(a[0]) || is_fin(a[1]);
  case L_INTV: case L_ENUM: return 1;
  default: return 0;
  }
}

V tl_isfinite(V s) {
  if (VK(s) != K_SET && VK(s) != K_LAZY) tl_fail(75, "IsFiniteSet");
  return is_fin(s) ? VTRUE : VFALSE;
}

int64_t set_card_lazy(V s) {
  if ((VK(s) != K_SET && VK(s) != K_LAZY) || (VK(s) == K_LAZY && !is_fin(s))) tl_fail(75, "Cardinality");
  return (int64_t)VN(set_force(s));
}

static int kmix(V x, V y) {
  uint32_t kx = VK(x), ky = VK(y);
  return kx != ky && kx != K_MV && ky != K_MV;
}

static V cup_scan(V a, const V *b, uint32_t nb) {
  uint32_t na = VN(a);
  size_t m = tmp_mark(), w = 0;
  V *o = tmp_alloc(na + nb);
  for (uint32_t i = 0; i < na; i++) o[w++] = VD(a)[i];
  for (uint32_t j = 0; j < nb; j++) {
    uint32_t i = 0;
    while (i < na && !veq(VD(a)[i], b[j])) i++;
    if (i == na) o[w++] = b[j];
  }
  V r = mk_lazy(L_ENUM, o, w);
  tmp_release(m);
  return r;
}

V set_union(V a, V b) {
  if ((VK(a) != K_SET && VK(a) != K_LAZY) || (VK(b) != K_SET && VK(b) != K_LAZY)) tl_fail(75, "union");
  if (is_enum(a) && is_enum(b) && (VK(a) == K_LAZY || VK(b) == K_LAZY)) {
    if (!VN(a)) return b;
    b = set_force(b);
    return cup_scan(a, VD(b), VN(b));
  }
  if (VK(a) == K_LAZY || VK(b) == K_LAZY) { V x[2] = {a, b}; return mk_lazy(L_CUP, x, 2); }
  uint32_t na = VN(a), nb = VN(b), i = 0, j = 0;
  if (na == 0) return b;
  if (nb == 0) return a;
  if (kmix(VD(a)[na - 1], VD(b)[nb - 1])) return cup_scan(a, VD(b), nb);
  size_t m = tmp_mark(), w = 0;
  V *o = tmp_alloc(na + nb);
  uint32_t *da = VD(a), *db = VD(b);
  while (i < na && j < nb) {
    int c = vcmp(da[i], db[j]);
    if (c < 0) o[w++] = da[i++];
    else if (c > 0) o[w++] = db[j++];
    else { o[w++] = da[i++]; j++; }
  }
  while (i < na) o[w++] = da[i++];
  while (j < nb) o[w++] = db[j++];
  V r = mk_set_sorted(o, w);
  tmp_release(m);
  return r;
}

static V set_add_k(V s, V x, int er) {
  if (VK(s) != K_SET && VK(s) != K_LAZY) tl_fail(75, "union");
  if (VK(s) == K_LAZY) { V e = x; return set_union(s, mk_set(&e, 1)); }
  if (VK(x) == K_LAZY) x = v_norm(x);
  int can_m = tl_transient && !((s | x) & VT);
  uint64_t mk = ((uint64_t)s << 32) | x;
  if (can_m) {
    V mr = umemo_get(mk, (uint32_t)UM_ADD << 28);
    if (mr != VNONE) return mr;
  }
  uint32_t n = VN(s), *d = VD(s);
  if (!er && n && kmix(d[n - 1], x)) return cup_scan(s, &x, 1);
  uint32_t lo = 0, hi = n;
  while (lo < hi) {
    uint32_t mid = (lo + hi) >> 1;
    V dm = d[mid];
    int c = er ? -vcmp_fast(x, dm) : vcmp_fast(dm, x);
    if (c == 0) return s;
    if (c < 0) lo = mid + 1; else hi = mid;
  }
  TLC(TLC_SETMK);
  if (tl_transient
#ifdef TLAC_LAZY_FCN
      || ((s | x) & VT)
#endif
  ) {
    TLC(TLC_TRANS);
    uint64_t words = (4 + (uint64_t)(n + 1) + 3) & ~3ull;
    if (tl_ta_top + words > TA_PIN_BASE) tl_fail(75 | TL_LOCAL, "transient arena full: one expansion built more than 4 GiB of intermediate values");
    uint32_t *e = tl_ta + tl_ta_top;
    uint32_t hl = 0;
#ifdef TLAC_LAZY_FCN
    if (VHASLAZY(s) || VHASLAZY(x)) hl = F_HAS_LAZY;
#endif
    e[0] = K_SET | hl; e[1] = n + 1; e[2] = 0; e[3] = 0;
    if (lo) memcpy(e + 4, d, (size_t)lo * 4);
    e[4 + lo] = x;
    if (lo < n) memcpy(e + 5 + lo, d + lo, (size_t)(n - lo) * 4);
    V id = VT | (K_SET << VKSHIFT) | (V)(tl_ta_top >> 2);
    tl_ta_top += words;
    if (can_m) pmemo_tag(e, id, mk, (uint32_t)UM_ADD << 28);
    TL_CHECK_HAS_LAZY(id);
    return id;
  }
  size_t m = tmp_mark();
  V *o = tmp_alloc(n + 1);
  if (lo) memcpy(o, d, (size_t)lo * 4);
  o[lo] = x;
  if (lo < n) memcpy(o + lo + 1, d + lo, (size_t)(n - lo) * 4);
  V r = intern(K_SET, n + 1, o);
  tmp_release(m);
  return r;
}

V set_add(V s, V x) { return set_add_k(s, x, 0); }
V set_add_rev(V x, V s) {
  if (VK(s) != K_SET && VK(s) != K_LAZY) tl_fail(75, "union");
  if (VK(s) == K_LAZY) { V e = x; return set_union(mk_set(&e, 1), s); }
  return set_add_k(s, x, 0);
}
V set_add_in(V s, V x) { return set_add_k(s, x, 1); }

V set_del_at(V s, uint32_t idx) {
  uint32_t n = VN(s);
  if (n == 1) return VEMPTY_SET;
  int can_m = tl_transient && !(s & VT);
  uint64_t mk = ((uint64_t)s << 32) | idx;
  if (can_m) {
    V mr = umemo_get(mk, (uint32_t)UM_DEL << 28);
    if (mr != VNONE) return mr;
  }
  TLC(TLC_SETMK);
  uint32_t *d = VD(s);
  if (tl_transient
#ifdef TLAC_LAZY_FCN
      || (s & VT)
#endif
  ) {
    TLC(TLC_TRANS);
    uint64_t words = (4 + (uint64_t)(n - 1) + 3) & ~3ull;
    if (tl_ta_top + words > TA_PIN_BASE) tl_fail(75 | TL_LOCAL, "transient arena full: one expansion built more than 4 GiB of intermediate values");
    uint32_t *e = tl_ta + tl_ta_top;
    uint32_t hl = 0;
#ifdef TLAC_LAZY_FCN
    if (VHASLAZY(s)) {
      for (uint32_t i = 0; i < n; i++) if (i != idx && VHASLAZY(d[i])) { hl = F_HAS_LAZY; break; }
    }
#endif
    e[0] = K_SET | hl; e[1] = n - 1; e[2] = 0; e[3] = 0;
    if (idx) memcpy(e + 4, d, (size_t)idx * 4);
    if (idx + 1 < n) memcpy(e + 4 + idx, d + idx + 1, (size_t)(n - 1 - idx) * 4);
    V id = VT | (K_SET << VKSHIFT) | (V)(tl_ta_top >> 2);
    tl_ta_top += words;
    if (can_m) pmemo_tag(e, id, mk, (uint32_t)UM_DEL << 28);
    TL_CHECK_HAS_LAZY(id);
    return id;
  }
  size_t m = tmp_mark();
  V *o = tmp_alloc(n - 1);
  if (idx) memcpy(o, d, (size_t)idx * 4);
  if (idx + 1 < n) memcpy(o + idx, d + idx + 1, (size_t)(n - 1 - idx) * 4);
  V r = intern(K_SET, n - 1, o);
  tmp_release(m);
  return r;
}

V set_first(V s) {
  s = set_force(s);
  if (!VN(s)) tl_fail(75, "CHOOSE");
  return VD(s)[0];
}

V set_del_first(V s) {
  s = set_force(s);
  if (!VN(s)) tl_fail(75, "CHOOSE");
  return set_del_at(s, 0);
}

V set_del(V s, V x) {
  need_set(s);
  if (VK(x) == K_LAZY) x = v_norm(x);
  if (VK(s) == K_LAZY) return set_diff(s, mk_set(&x, 1));
  uint32_t n = VN(s), *d = VD(s);
  uint32_t lo = 0, hi = n;
  while (lo < hi) {
    uint32_t mid = (lo + hi) >> 1;
    int c = vcmp(d[mid], x);
    if (c == 0) return set_del_at(s, mid);
    if (c < 0) lo = mid + 1; else hi = mid;
  }
  return s;
}

V set_inter(V a, V b) {
  if (VK(a) != K_SET) {
    if (VK(b) == K_SET) { V t = a; a = b; b = t; }
    else if (VK(a) == K_LAZY || VK(b) == K_LAZY) { V x[2] = {a, b}; return mk_lazy(L_CAP, x, 2); }
    else tl_fail(75, "not a set");
  }
  uint32_t na = VN(a);
  if (na == 0) return VEMPTY_SET;
  size_t m = tmp_mark(), w = 0;
  V *o = tmp_alloc(na);
  uint32_t *da = VD(a);
  if (VK(b) == K_SET) {
    uint32_t nb = VN(b), *db = VD(b), i = 0, j = 0;
    while (i < na && j < nb) {
      int c = vcmp(da[i], db[j]);
      if (c < 0) i++;
      else if (c > 0) j++;
      else { o[w++] = da[i++]; j++; }
    }
  } else {
    for (uint32_t i = 0; i < na; i++) if (set_mem(b, da[i])) o[w++] = da[i];
  }
  V r = w == na ? a : mk_set_sorted(o, w);
  tmp_release(m);
  return r;
}

V set_diff(V a, V b) {
  need_set(a);
  if (VK(a) == K_LAZY) { V x[2] = {a, b}; return mk_lazy(L_DIFF, x, 2); }
  uint32_t na = VN(a);
  if (na == 0) return VEMPTY_SET;
  size_t m = tmp_mark(), w = 0;
  V *o = tmp_alloc(na);
  uint32_t *da = VD(a);
  if (VK(b) == K_SET) {
    uint32_t nb = VN(b), *db = VD(b), i = 0, j = 0;
    if (nb == 0) { tmp_release(m); return a; }
    while (i < na && j < nb) {
      int c = vcmp(da[i], db[j]);
      if (c < 0) o[w++] = da[i++];
      else if (c > 0) j++;
      else { i++; j++; }
    }
    while (i < na) o[w++] = da[i++];
  } else {
    for (uint32_t i = 0; i < na; i++) if (!set_mem(b, da[i])) o[w++] = da[i];
  }
  V r = w == na ? a : mk_set_sorted(o, w);
  tmp_release(m);
  return r;
}

int set_subseteq(V a, V b) {
  if (VK(a) == K_LAZY && VSUB(a) == L_SUBSET && VK(b) == K_LAZY && VSUB(b) == L_SUBSET) return set_subseteq(VD(a)[0], VD(b)[0]);
  if (VK(a) == K_LAZY && !is_fin(a)) tl_fail(75, "subseteq");
  a = set_force(a);
  for (uint32_t i = 0; i < VN(a); i++) if (!set_mem(b, VD(a)[i])) return 0;
  return 1;
}

V set_bigunion(V s) {
  if (!can_enum(s)) tl_fail(75, "UNION");
  s = set_force(s);
  for (uint32_t i = 0; i < VN(s); i++) if (!can_enum(VD(s)[i])) tl_fail(75, "UNION");
  V r = mk_set_sorted(NULL, 0);
  for (uint32_t i = 0; i < VN(s); i++) r = set_union(r, set_force(VD(s)[i]));
  return r;
}

V set_subset(V s) { if (VK(s) != K_SET && VK(s) != K_LAZY) tl_fail(75, "SUBSET"); return mk_lazy(L_SUBSET, &s, 1); }
V set_fcns(V d, V r) {
  if (vhash_is_empty(r) && vhash_nonempty(d)) return VEMPTY_SET;
  V fd = VK(d) == K_SET ? d : try_force_cap(d, 4096u, 0);
  V a[2] = {(fd != VNONE && VK(fd) == K_SET) ? fd : d, r};
  return mk_lazy(L_FCNS, a, 2);
}
V set_seqs(V s) { return mk_lazy(L_SEQ, &s, 1); }
V set_prod(V *s, size_t n) { return mk_lazy(L_PROD, s, n); }

V set_rcds(V *k, V *s, size_t n) {
  size_t m = tmp_mark();
  uint32_t *idx = (uint32_t *)tmp_alloc(n);
  V *a = tmp_alloc(2 * n);
  for (size_t i = 0; i < n; i++) idx[i] = (uint32_t)i;
  V *save = qs_keys;
  qs_keys = k;
  qsort(idx, n, sizeof(uint32_t), cmp_idx);
  qs_keys = save;
  for (size_t i = 0; i < n; i++) { a[i] = k[idx[i]]; a[n + i] = s[idx[i]]; }
  V r = mk_lazy(L_RCDS, a, 2 * n);
  tmp_release(m);
  return r;
}

static void need_fcn(V f) {
  if (VK(f) != K_FCN) tl_fail(75, "not a function");
}

V fcn_apply_fr(V f, V x) {
  need_fcn(f);
#ifdef TLAC_LAZY_FCN
  if (VLAZYF(f)) return lzf_apply_sel(f, x, 0);
#endif
  if (VK(x) == K_LAZY) x = v_norm(x);
  uint32_t n = VN(f), *k = fkeys(f), *v = fvals(f);
  for (uint32_t i = 0; i < n; i++) if (veq(k[i], x)) return v[i];
  tl_fail(75, "domain");
}

V fcn_apply_pos(V f, V x, uint32_t *pos) {
  TLC(TLC_APPLY);
  need_fcn(f);
#ifdef TLAC_LAZY_FCN
  if (VLAZYF(f)) { *pos = 0; return lzf_apply_sel(f, x, 0); }
#endif
  if (VK(x) == K_LAZY) x = v_norm(x);
  if ((VK(x) != K_STR && VN(f) && is_rec(f)) || !fcn_find(f, x, pos)) tl_fail(75, "domain");
  return fvals(f)[*pos];
}

V fcn_apply_slow(V f, V x) {
  TLC(TLC_APPLY);
  need_fcn(f);
#ifdef TLAC_LAZY_FCN
  if (VLAZYF(f)) return lzf_apply_sel(f, x, 0);
#endif
  if (VK(x) == K_LAZY) x = v_norm(x);
  uint32_t pos;
  if ((VK(x) != K_STR && VN(f) && is_rec(f)) || !fcn_find(f, x, &pos)) tl_fail(75, "domain");
  return fvals(f)[pos];
}

V fcn_apply2(V f, V a, V b) {
  need_fcn(f);
#ifdef TLAC_LAZY_FCN
  if (VLAZYF(f)) { V t[2] = {a, b}; return lzf_apply_sel(f, mk_seq(t, 2), 0); }
#endif
  if (__builtin_expect(VK(a) == K_LAZY, 0)) a = v_norm(a);
  if (__builtin_expect(VK(b) == K_LAZY, 0)) b = v_norm(b);
  uint32_t n = VN(f);
  if (n && !is_rec(f)) {
    uint32_t *fk = fkeys(f);
    uint32_t lo = 0, hi = n;
    while (lo < hi) {
      uint32_t mid = (lo + hi) >> 1;
      V k = fk[mid];
      if (__builtin_expect(VK(k) != K_FCN || !VSEQ(k) || VN(k) != 2, 0)) goto slow;
      uint32_t *kv = fvals(k);
      int c = vcmp(kv[0], a);
      if (!c) c = vcmp(kv[1], b);
      if (!c) { TLC(TLC_APPLY); return fvals(f)[mid]; }
      if (c < 0) lo = mid + 1;
      else hi = mid;
    }
  }
slow:;
  V t[2] = {a, b};
  return fcn_apply(f, mk_seq(t, 2));
}

V rec_get(V r, V field) {
  TL_FORCE_LAZY(r);
  return fcn_apply(r, field);
}

V rec_get_slow(V r, V field, uint64_t *ic) {
  need_fcn(r);
  TL_FORCE_LAZY(r);
  uint32_t pos;
  if (VK(field) == K_STR && fcn_find(r, field, &pos)) {
    if (is_rec(r)) *ic = ((uint64_t)rec_shape(r) << 32) | pos;
    return fvals(r)[pos];
  }
  return fcn_apply(r, field);
}

V fcn_domain(V f) {
  need_fcn(f);
#ifdef TLAC_LAZY_FCN
  if (VLAZYF(f)) {
    V forced = vp(f)[4 + LZF_HDR];
    return forced != VNONE ? fcn_domain(forced) : lzf_dom(f);
  }
#endif
  if (is_rec(f)) return rec_shape(f);
  return mk_set_sorted(VD(f), VN(f));
}

static _Noreturn void except_fail(void) { tl_fail(75, "EXCEPT"); }

V fcn_select(V f, V *path, int plen) {
  for (int i = 0; i < plen; i++) {
    if (VK(f) != K_FCN) except_fail();
#ifdef TLAC_LAZY_FCN
    if (VLAZYF(f)) {
      f = lzf_apply_sel(f, path[i], 1);
      if (f == VNONE) return VNONE;
      continue;
    }
#endif
    uint32_t pos;
    if (!fcn_find(f, path[i], &pos)) return VNONE;
    f = fvals(f)[pos];
  }
  return f;
}

V fcn_select1_pos(V f, V k, uint32_t *pos) {
  if (VK(f) != K_FCN) except_fail();
  TL_ASSERT_NOT_LAZY(f);
  if (VK(k) == K_LAZY) k = v_norm(k);
  if (!fcn_find(f, k, pos)) return VNONE;
  return fvals(f)[*pos];
}

V fcn_update1_pos(V f, uint32_t pos, V nv) {
  uint32_t n = VN(f);
  V *fv = fvals(f);
  V sub = VK(nv) == K_LAZY ? v_norm(nv) : nv;
  if (sub == fv[pos]) return f;
  int can_m = tl_transient && !((f | sub) & VT) && pos < (1u << 28);
  uint64_t mk = ((uint64_t)f << 32) | sub;
  uint32_t mm = ((uint32_t)UM_UPD << 28) | pos;
  if (can_m) {
    V mr = umemo_get(mk, mm);
    if (mr != VNONE) return mr;
  }
  TLC(TLC_EXCEPT);
  if (is_rec(f)) {
    uint32_t ff = VRS(f) ? 0u : (vp(f)[0] & F_FCN);
    if (tl_transient
#ifdef TLAC_LAZY_FCN
        || ((f | sub) & VT)
#endif
    ) {
      TLC(TLC_TRANS);
      uint64_t words = (5 + (uint64_t)n + 3) & ~3ull;
      if (tl_ta_top + words > TA_PIN_BASE) tl_fail(75 | TL_LOCAL, "transient arena full: one expansion built more than 4 GiB of intermediate values");
      uint32_t *e = tl_ta + tl_ta_top;
      uint32_t hl = 0;
#ifdef TLAC_LAZY_FCN
      if (VHASLAZY(sub)) hl = F_HAS_LAZY;
      else if (VHASLAZY(f)) {
        for (uint32_t i = 0; i < n; i++) if (i != pos && VHASLAZY(fv[i])) { hl = F_HAS_LAZY; break; }
      }
#endif
      e[0] = K_FCN | F_REC | ff | hl; e[1] = n; e[2] = 0; e[3] = 0;
      e[4] = rec_shape(f);
      memcpy(e + 5, fv, (size_t)n * 4);
      e[5 + pos] = sub;
      V id = VT | (K_FCN << VKSHIFT) | (V)(tl_ta_top >> 2);
      tl_ta_top += words;
      if (can_m) pmemo_tag(e, id, mk, mm);
      TL_CHECK_HAS_LAZY(id);
      return id;
    }
    size_t m = tmp_mark();
    V *w = tmp_alloc(n);
    memcpy(w, fv, (size_t)n * 4);
    w[pos] = sub;
    V r = mk_rec_f(rec_shape(f), w, n, ff);
    tmp_release(m);
    return r;
  }
  uint32_t w0 = vp(f)[0], pl = plen_of(w0, n);
  uint32_t bw0 = w0 & (0xffu | F_SEQ | F_REC | F_FCN);
  if (tl_transient
#ifdef TLAC_LAZY_FCN
      || ((f | sub) & VT)
#endif
  ) {
    TLC(TLC_TRANS);
    uint64_t words = (4 + (uint64_t)pl + 3) & ~3ull;
    if (tl_ta_top + words > TA_PIN_BASE) tl_fail(75 | TL_LOCAL, "transient arena full: one expansion built more than 4 GiB of intermediate values");
    uint32_t *e = tl_ta + tl_ta_top;
    uint32_t *fd = VD(f);
    uint32_t voff = (uint32_t)(fv - fd);
    uint32_t hl = 0;
#ifdef TLAC_LAZY_FCN
    if (VHASLAZY(sub)) hl = F_HAS_LAZY;
    else if (VHASLAZY(f)) {
      uint32_t st = (bw0 & F_SEQ) ? n : 0u;
      for (uint32_t i = st; i < pl; i++) if (i != voff + pos && VHASLAZY(fd[i])) { hl = F_HAS_LAZY; break; }
    }
#endif
    e[0] = bw0 | hl; e[1] = n; e[2] = 0; e[3] = 0;
    memcpy(e + 4, fd, (size_t)pl * 4);
    e[4 + voff + pos] = sub;
    V id = VT | (K_FCN << VKSHIFT) | (V)(tl_ta_top >> 2);
    tl_ta_top += words;
    if (can_m) pmemo_tag(e, id, mk, mm);
    TL_CHECK_HAS_LAZY(id);
    return id;
  }
  size_t m = tmp_mark();
  V *p = tmp_alloc(pl);
  memcpy(p, VD(f), (size_t)pl * 4);
  p[(fv - VD(f)) + pos] = sub;
  V r = mkv(bw0, n, p);
  tmp_release(m);
  return r;
}

V fcn_update1_own_pos(V f, uint32_t pos, V nv) {
  TL_ASSERT_NOT_LAZY(f);
  if (!(f & VT)) return fcn_update1_pos(f, pos, nv);
  V *fv = fvals(f);
  V sub = VK(nv) == K_LAZY ? v_norm(nv) : nv;
  if (sub == fv[pos]) return f;
  vp(f)[3] = 0;
  fv[pos] = sub;
#ifdef TLAC_LAZY_FCN
  uint32_t *fe = vp(f);
  if (VHASLAZY(sub)) fe[0] |= F_HAS_LAZY;
  else if (fe[0] & F_HAS_LAZY) {
    uint32_t n = fe[1], pl = plen_of(fe[0], n);
    uint32_t st = (fe[0] & F_SEQ) ? n : (fe[0] & F_REC) ? 1u : 0u;
    int any = 0;
    for (uint32_t i = st; i < pl; i++) if (VHASLAZY(fe[4 + i])) { any = 1; break; }
    if (!any) fe[0] &= ~F_HAS_LAZY;
  }
  TL_CHECK_HAS_LAZY(f);
#endif
  return f;
}

V fcn_update_own(V f, V *path, int plen, V nv) {
#ifdef TLAC_LAZY_FCN
  if (VLAZYF(f)) return fcn_update(f, path, plen, nv);
#endif
  if (plen == 0 || !(f & VT)) return fcn_update(f, path, plen, nv);
  need_fcn(f);
  uint32_t pos;
  if (!fcn_find(f, path[0], &pos)) return f;
  vp(f)[3] = 0;
  V *fv = fvals(f);
  V sub = fcn_update(fv[pos], path + 1, plen - 1, nv);
  fv[pos] = sub;
#ifdef TLAC_LAZY_FCN
  uint32_t *fe = vp(f);
  if (VHASLAZY(sub)) fe[0] |= F_HAS_LAZY;
  else if (fe[0] & F_HAS_LAZY) {
    uint32_t n = fe[1], pl = plen_of(fe[0], n);
    uint32_t st = (fe[0] & F_SEQ) ? n : (fe[0] & F_REC) ? 1u : 0u;
    int any = 0;
    for (uint32_t i = st; i < pl; i++) if (VHASLAZY(fe[4 + i])) { any = 1; break; }
    if (!any) fe[0] &= ~F_HAS_LAZY;
  }
  TL_CHECK_HAS_LAZY(f);
#endif
  return f;
}

V fcn_update(V f, V *path, int plen, V nv) {
  if (plen == 0) return VK(nv) == K_LAZY ? v_norm(nv) : nv;
  need_fcn(f);
#ifdef TLAC_LAZY_FCN
  if (VLAZYF(f)) return lzf_take_except(f, path, plen, VK(nv) == K_LAZY ? v_norm(nv) : nv);
#endif
  uint32_t pos;
  if (!fcn_find(f, path[0], &pos)) return f;
  if (plen == 1) return fcn_update1_pos(f, pos, nv);
  V *fv = fvals(f);
  V sub = fcn_update(fv[pos], path + 1, plen - 1, nv);
  return fcn_update1_pos(f, pos, sub);
}

static void need_seq(V s) {
  if (!is_seqv(s)) tl_fail(255, "not a sequence");
}

int64_t seq_len_slow(V s) {
  TL_FORCE_LAZY(s);
  if (VK(s) == K_STR) return (int64_t)strlen(str_txt(s));
  need_seq(s);
  return VN(s);
}
V seq_head_slow(V s) {
  TL_FORCE_LAZY(s);
  if (VK(s) == K_STR) {
    const char *t = str_txt(s);
    if (!*t) tl_fail(255, "empty sequence");
    return tl_str_of(t, 1);
  }
  need_seq(s);
  if (!VN(s)) tl_fail(255, "empty sequence");
  return VD(s)[VN(s)];
}

V tl_str_tup(V s) {
  const char *t = str_txt(s);
  size_t n = strlen(t), m = tmp_mark();
  V *e = tmp_alloc(n + 1);
  for (size_t i = 0; i < n; i++) e[i] = tl_str_of(t + i, 1);
  V r = mk_seq(e, n);
  tmp_release(m);
  return r;
}

static V str_cat(V a, V b) {
  if (VK(b) != K_STR) tl_fail(255, "not a string");
  const char *x = str_txt(a), *y = str_txt(b);
  size_t nx = strlen(x), ny = strlen(y);
  char *t = malloc(nx + ny + 1);
  if (!t) { perror("malloc"); exit(75); }
  memcpy(t, x, nx);
  memcpy(t + nx, y, ny);
  V r = tl_str_of(t, nx + ny);
  free(t);
  return r;
}

static inline V seq_ta_build(uint32_t m, const uint32_t *sv, uint32_t nc, int has_x, V x, int s_hl, int can_m, uint64_t mk, uint32_t tag) {
  TLC(TLC_FCNMK);
  TLC(TLC_TRANS);
  uint64_t words = (4 + 2 * (uint64_t)m + 3) & ~3ull;
  if (tl_ta_top + words > TA_PIN_BASE) tl_fail(75 | TL_LOCAL, "transient arena full: one expansion built more than 4 GiB of intermediate values");
  uint32_t *e = tl_ta + tl_ta_top;
  uint32_t hl = 0;
#ifdef TLAC_LAZY_FCN
  if (has_x && VHASLAZY(x)) hl = F_HAS_LAZY;
  else if (s_hl) {
    for (uint32_t i = 0; i < nc; i++) if (VHASLAZY(sv[i])) { hl = F_HAS_LAZY; break; }
  }
#else
  (void)s_hl;
#endif
  e[0] = K_FCN | F_SEQ | hl; e[1] = m; e[2] = 0; e[3] = 0;
  for (uint32_t i = 0; i < m; i++) e[4 + i] = v_int((int64_t)i + 1);
  for (uint32_t i = 0; i < nc; i++) e[4 + m + i] = sv[i];
  if (has_x) e[4 + m + nc] = x;
  V id = VT | (K_FCN << VKSHIFT) | (V)(tl_ta_top >> 2);
  tl_ta_top += words;
  if (can_m) pmemo_tag(e, id, mk, tag);
  TL_CHECK_HAS_LAZY(id);
  return id;
}

V seq_tail(V s) {
  TLC(TLC_SEQ);
  TL_FORCE_LAZY(s);
  if (VK(s) == K_STR) {
    const char *t = str_txt(s);
    if (!*t) tl_fail(255, "empty sequence");
    return tl_str_of(t + 1, strlen(t) - 1);
  }
  need_seq(s);
  uint32_t n = VN(s);
  if (!n) tl_fail(255, "empty sequence");
  if (n == 1) return VEMPTY_SEQ;
  int can_m = tl_transient && !(s & VT);
  uint64_t mk = (uint64_t)s;
  if (can_m) {
    V mr = umemo_get(mk, (uint32_t)UM_TAIL << 28);
    if (mr != VNONE) return mr;
  }
  if (tl_transient
#ifdef TLAC_LAZY_FCN
      || (s & VT)
#endif
  ) {
#ifdef TLAC_LAZY_FCN
    int shl = VHASLAZY(s);
#else
    int shl = 0;
#endif
    return seq_ta_build(n - 1, VD(s) + n + 1, n - 1, 0, 0, shl, can_m, mk, (uint32_t)UM_TAIL << 28);
  }
  return mk_seq(VD(s) + n + 1, n - 1);
}

V seq_tail_append(V s, V x) {
  TLC(TLC_SEQ);
  TL_FORCE_LAZY(s);
  if (VK(s) == K_STR) return seq_tail(seq_append(s, x));
  need_seq(s);
  if (VK(x) == K_LAZY) x = v_norm(x);
  uint32_t n = VN(s);
  if (!n) return VEMPTY_SEQ;
  int can_m = tl_transient && !((s | x) & VT);
  uint64_t mk = ((uint64_t)s << 32) | x;
  if (can_m) {
    V mr = umemo_get(mk, (uint32_t)UM_STA << 28);
    if (mr != VNONE) return mr;
  }
  if (tl_transient
#ifdef TLAC_LAZY_FCN
      || ((s | x) & VT)
#endif
  ) {
#ifdef TLAC_LAZY_FCN
    int shl = VHASLAZY(s);
#else
    int shl = 0;
#endif
    return seq_ta_build(n, VD(s) + n + 1, n - 1, 1, x, shl, can_m, mk, (uint32_t)UM_STA << 28);
  }
  size_t m = tmp_mark();
  V *v = tmp_alloc(n);
  if (n > 1) memcpy(v, VD(s) + n + 1, (size_t)(n - 1) * 4);
  v[n - 1] = x;
  V r = mk_seq(v, n);
  tmp_release(m);
  return r;
}

V seq_append(V s, V x) {
  TLC(TLC_SEQ);
  TL_FORCE_LAZY(s);
  if (VK(s) == K_STR) return str_cat(s, x);
  need_seq(s);
  if (VK(x) == K_LAZY) x = v_norm(x);
  uint32_t n = VN(s);
  int can_m = tl_transient && !((s | x) & VT);
  uint64_t mk = ((uint64_t)s << 32) | x;
  if (can_m) {
    V mr = umemo_get(mk, (uint32_t)UM_APP << 28);
    if (mr != VNONE) return mr;
  }
  if (tl_transient
#ifdef TLAC_LAZY_FCN
      || ((s | x) & VT)
#endif
  ) {
#ifdef TLAC_LAZY_FCN
    int shl = VHASLAZY(s);
#else
    int shl = 0;
#endif
    return seq_ta_build(n + 1, VD(s) + n, n, 1, x, shl, can_m, mk, (uint32_t)UM_APP << 28);
  }
  size_t m = tmp_mark();
  V *v = tmp_alloc(n + 1);
  memcpy(v, VD(s) + n, (size_t)n * 4);
  v[n] = x;
  V r = mk_seq(v, n + 1);
  tmp_release(m);
  return r;
}

V seq_concat(V a, V b) {
  TLC(TLC_SEQ);
  TL_FORCE_LAZY(a); TL_FORCE_LAZY(b);
  if (VK(a) == K_STR) return str_cat(a, b);
  if (VK(b) == K_STR && is_seqv(a)) b = tl_str_tup(b);
  need_seq(a);
  need_seq(b);
  uint32_t na = VN(a), nb = VN(b);
  if (!na) return b;
  if (!nb) return a;
  size_t m = tmp_mark();
  V *v = tmp_alloc(na + nb);
  memcpy(v, VD(a) + na, (size_t)na * 4);
  memcpy(v + na, VD(b) + nb, (size_t)nb * 4);
  V r = mk_seq(v, na + nb);
  tmp_release(m);
  return r;
}

V seq_subseq(V s, int64_t lo, int64_t hi) {
  TLC(TLC_SEQ);
  TL_FORCE_LAZY(s);
  if (VK(s) == K_STR) {
    const char *t = str_txt(s);
    int64_t n = (int64_t)strlen(t);
    if (lo > hi) return tl_str_of("", 0);
    if (lo < 1 || lo > n || hi > n) tl_fail(255, "SubSeq");
    return tl_str_of(t + lo - 1, (size_t)(hi - lo + 1));
  }
  need_seq(s);
  int64_t n = VN(s);
  if (lo > hi) return VEMPTY_SEQ;
  if (lo < 1 || lo > n || hi > n) tl_fail(255, "SubSeq");
  return mk_seq(VD(s) + n + lo - 1, (size_t)(hi - lo + 1));
}

void tl_assert(V cond, V msg) {
  (void)msg;
  if (cond != VTRUE) tl_fail(14, "Assert failed");
}

V tl_tostring(V v) {
  char *t = NULL;
  size_t n = 0;
  FILE *f = open_memstream(&t, &n);
  if (!f) { perror("open_memstream"); exit(75); }
  tl_print(f, v);
  fclose(f);
  V r = tl_str_of(t, n);
  free(t);
  return r;
}

V tl_tostring_rec(const V *k, const V *v, size_t n) {
  char *t = NULL;
  size_t len = 0;
  FILE *f = open_memstream(&t, &len);
  if (!f) { perror("open_memstream"); exit(75); }
  fputc('[', f);
  for (size_t i = 0; i < n; i++) {
    if (i) fputs(", ", f);
    const char *nm = str_name_acq(k[i] & VIDX);
    if (!nm) nm = "?";
    fputs(nm, f);
    fputs(" |-> ", f);
    tl_print(f, v[i]);
  }
  fputc(']', f);
  fclose(f);
  V r = tl_str_of(t, len);
  free(t);
  return r;
}

static void pstr(FILE *f, const char *s) {
  fputc('"', f);
  for (; *s; s++) {
    if (*s == '"' || *s == '\\') { fputc('\\', f); fputc(*s, f); }
    else if (*s == '\n') fputs("\\n", f);
    else if (*s == '\t') fputs("\\t", f);
    else if (*s == '\r') fputs("\\r", f);
    else if (*s == '\f') fputs("\\f", f);
    else fputc(*s, f);
  }
  fputc('"', f);
}

static int is_ident(const char *s) {
  if (!*s) return 0;
  for (; *s; s++) if (!(*s == '_' || (*s >= '0' && *s <= '9') || (*s >= 'a' && *s <= 'z') || (*s >= 'A' && *s <= 'Z'))) return 0;
  return 1;
}

static int is_tla_name(const char *s) {
  size_t n = 0;
  int has_alpha = 0;
  for (; s[n]; n++) {
    unsigned char c = (unsigned char)s[n];
    if (c == '_') continue;
    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')) { has_alpha = 1; continue; }
    if (c >= '0' && c <= '9') continue;
    return 0;
  }
  if (!has_alpha) return 0;
  if (n >= 4 && (s[0] == 'W' || s[0] == 'S') && s[1] == 'F' && s[2] == '_') return 0;
  return 1;
}

static void pstr_dot(FILE *f, const char *s) {
  fputs("\\\"", f);
  for (; *s; s++) {
    unsigned char c = (unsigned char)*s;
    if (c == '"') fputs("\\\\\\\"", f);
    else if (c == '\\') fputs("\\\\\\\\", f);
    else if (c == '\n') fputs("\\\\n", f);
    else if (c == '\t') fputs("\\\\t", f);
    else if (c == '\r') fputs("\\\\r", f);
    else fputc(c, f);
  }
  fputs("\\\"", f);
}

static void praw_dot(FILE *f, const char *s) {
  for (; *s; s++) {
    unsigned char c = (unsigned char)*s;
    if (c == '"') fputs("\\\"", f);
    else if (c == '\\') fputs("\\\\", f);
    else if (c == '\n') fputs("\\n", f);
    else fputc(c, f);
  }
}

static int is_fin(V s);
static void pr(FILE *f, V v, int q) {
  if (v == VNONE) { fputs("null", f); return; }
  switch (VK(v)) {
  case K_BOOL: fputs(v == VTRUE ? "TRUE" : "FALSE", f); return;
  case K_INT: fprintf(f, "%lld", (long long)ival(v)); return;
  case K_STR: {
    const char *nm = str_name_acq(v & VIDX);
    if (!nm) nm = "?";
    if (q == 2) pstr_dot(f, nm); else pstr(f, nm);
    return;
  }
  case K_SET:
    fputc('{', f);
    for (uint32_t i = 0; i < VN(v); i++) { if (i) fputs(", ", f); pr(f, VD(v)[i], q); }
    fputc('}', f);
    return;
  case K_FCN: {
#ifdef TLAC_LAZY_FCN
    if (VLAZYF(v)) {
      V forced = vp(v)[4 + LZF_HDR];
      if (forced != VNONE) { pr(f, forced, q); return; }
      V dm = lzf_dom(v);
      if (can_enum(dm)) { pr(f, fcn_force(v), q); return; }
      fputs(q == 2 ? "[x \\\\in " : "[x \\in ", f); pr(f, dm, q); fputs(" |-> <expression>]", f);
      return;
    }
#endif
    uint32_t n = VN(v), *k = fkeys(v), *x = fvals(v);
    if (VSEQ(v) || n == 0) {
      fputs("<<", f);
      for (uint32_t i = 0; i < n; i++) { if (i) fputs(", ", f); pr(f, x[i], q); }
      fputs(">>", f);
      return;
    }
    if (q == 1 ? is_reclit(v) : is_rec(v)) {
      int ok = 1;
      if (q != 1) {
        for (uint32_t i = 0; i < n; i++) {
          const char *nm = str_name_acq(k[i] & VIDX);
          if (!is_tla_name(nm ? nm : "?")) { ok = 0; break; }
        }
      }
      if (ok) {
        fputc('[', f);
        for (uint32_t i = 0; i < n; i++) {
          if (i) fputs(", ", f);
          const char *nm = str_name_acq(k[i] & VIDX);
          if (!nm) nm = "?";
          if (q == 1 && !is_ident(nm)) pstr(f, nm); else fputs(nm, f);
          fputs(" |-> ", f);
          pr(f, x[i], q);
        }
        fputc(']', f);
        return;
      }
    }
    fputc('(', f);
    for (uint32_t i = 0; i < n; i++) {
      if (i) fputs(" @@ ", f);
      pr(f, k[i], q); fputs(" :> ", f); pr(f, x[i], q);
    }
    fputc(')', f);
    return;
  }
  case K_LAZY: {
#ifdef TLAC_LAZY_FCN
    if (VSUB(v) == L_THUNK) { pr(f, tl_lzt_force(v, 1), q); return; }
#endif
    if (is_fin(v)) { pr(f, set_force(v), q); return; }
    uint32_t *a = VD(v);
    switch (VSUB(v)) {
    case L_NAT: fputs("Nat", f); return;
    case L_INT: fputs("Int", f); return;
    case L_STRING: fputs("STRING", f); return;
    case L_ANY: fputs("ANY", f); return;
    case L_SEQ: fputs("Seq(", f); pr(f, a[0], q); fputc(')', f); return;
    case L_SUBSET: {
      int par = VK(a[0]) == K_LAZY && !is_fin(a[0]) && (VSUB(a[0]) == L_CUP || VSUB(a[0]) == L_CAP || VSUB(a[0]) == L_DIFF);
      fputs(par ? "SUBSET (" : "SUBSET ", f);
      pr(f, a[0], q);
      if (par) fputc(')', f);
      return;
    }
    case L_FCNS: fputc('[', f); pr(f, a[0], q); fputs(" -> ", f); pr(f, a[1], q); fputc(']', f); return;
    case L_CUP: pr(f, a[0], q); fputs(q == 2 ? " \\\\cup " : " \\cup ", f); pr(f, a[1], q); return;
    case L_DIFF: pr(f, a[0], q); fputs(q == 2 ? " \\\\ " : " \\ ", f); pr(f, a[1], q); return;
    case L_CAP: pr(f, a[0], q); fputs(q == 2 ? " \\\\cap " : " \\cap ", f); pr(f, a[1], q); return;
    default: fputs("<infinite set>", f); return;
    }
  }
  case K_MV: {
    uint32_t r = v & VIDX;
    const char *nm = r < nmvnames && mvnames[r] ? mvnames[r] : "?";
    if (q == 2) praw_dot(f, nm); else fputs(nm, f);
    return;
  }
  }
}

void tl_print(FILE *f, V v) { pr(f, v, 0); }

void tl_oprint(FILE *f, V v) { pr(f, v, 1); }

void tl_print_dot(FILE *f, V v) { pr(f, v, 2); }

static inline void vhash_mix(uint64_t *h0, uint64_t *h1, uint64_t x) {
  uint64_t a = (*h0 ^ x) * 0x9e3779b97f4a7c15ull;
  a ^= a >> 31;
  uint64_t b = (*h1 ^ (x + 0x517cc1b727220a95ull)) * 0xff51afd7ed558ccdull;
  b ^= b >> 33;
  *h0 = a ^ (b >> 17);
  *h1 = b ^ (a >> 19);
}

static void vhash_str(uint64_t *h0, uint64_t *h1, const char *s) {
  size_t n = s ? strlen(s) : 0;
  vhash_mix(h0, h1, (uint64_t)n);
  size_t i = 0;
  for (; i + 8 <= n; i += 8) {
    uint64_t w;
    memcpy(&w, s + i, 8);
    vhash_mix(h0, h1, w);
  }
  if (i < n) {
    uint64_t w = 0;
    memcpy(&w, s + i, n - i);
    vhash_mix(h0, h1, w);
  }
}

void tl_vhash(V v, uint64_t *h0, uint64_t *h1) {
  if (v == VNONE) { vhash_mix(h0, h1, 0x100u); return; }
  if (v == VOOT) { vhash_mix(h0, h1, 0x101u); return; }
  switch (VK(v)) {
  case K_BOOL:
    vhash_mix(h0, h1, 1u);
    vhash_mix(h0, h1, v == VTRUE ? 1u : 0u);
    return;
  case K_INT:
    vhash_mix(h0, h1, 2u);
    vhash_mix(h0, h1, (uint64_t)ival(v));
    return;
  case K_STR: {
    vhash_mix(h0, h1, 3u);
    const char *s = str_name_acq(v & VIDX);
    vhash_str(h0, h1, s ? s : "");
    return;
  }
  case K_MV: {
    vhash_mix(h0, h1, 4u);
    uint32_t r = v & VIDX;
    vhash_str(h0, h1, r < nmvnames && mvnames[r] ? mvnames[r] : "");
    return;
  }
  case K_SET: {
    uint32_t n = VN(v), *d = VD(v);
    vhash_mix(h0, h1, 5u);
    vhash_mix(h0, h1, n);
    for (uint32_t i = 0; i < n; i++) tl_vhash(d[i], h0, h1);
    return;
  }
  case K_FCN: {
#ifdef TLAC_LAZY_FCN
    if (VLAZYF(v)) {
      V forced = vp(v)[4 + LZF_HDR];
      if (forced != VNONE) { tl_vhash(forced, h0, h1); return; }
      vhash_mix(h0, h1, 8u);
      tl_vhash(lzf_dom(v), h0, h1);
      return;
    }
#endif
    uint32_t n = VN(v), *k = fkeys(v), *x = fvals(v);
    vhash_mix(h0, h1, 6u);
    vhash_mix(h0, h1, n);
    for (uint32_t i = 0; i < n; i++) {
      tl_vhash(k[i], h0, h1);
      tl_vhash(x[i], h0, h1);
    }
    return;
  }
  case K_LAZY: {
    uint32_t sub = VSUB(v), n = VN(v), *a = VD(v);
    vhash_mix(h0, h1, 7u);
    vhash_mix(h0, h1, sub);
    vhash_mix(h0, h1, n);
    if (sub == L_ENUM) {
      uint64_t s0 = 0, s1 = 0;
      for (uint32_t i = 0; i < n; i++) {
        uint64_t e0 = 0x243f6a8885a308d3ull, e1 = 0x13198a2e03707344ull;
        tl_vhash(a[i], &e0, &e1);
        s0 += e0;
        s1 += e1;
      }
      vhash_mix(h0, h1, s0);
      vhash_mix(h0, h1, s1);
    } else {
#ifdef TLAC_LAZY_FCN
      if (sub == L_THUNK) return;
#endif
      for (uint32_t i = 0; i < n; i++) tl_vhash(a[i], h0, h1);
    }
    return;
  }
  }
}

static inline uint64_t vhash_mix64(uint64_t k) {
  k ^= k >> 30;
  k *= 0xbf58476d1ce4e5b9ull;
  k ^= k >> 27;
  k *= 0x94d049bb133111ebull;
  return k ^ (k >> 31);
}

typedef struct { uint64_t e0, e1; } vh_pair_t;

static int vh_pair_cmp(const void *pa, const void *pb) {
  const vh_pair_t *a = (const vh_pair_t *)pa, *b = (const vh_pair_t *)pb;
  if (a->e0 != b->e0) return a->e0 < b->e0 ? -1 : 1;
  if (a->e1 != b->e1) return a->e1 < b->e1 ? -1 : 1;
  return 0;
}

static V vhash_try_force(V v) {
  V r = try_force_cap(v, 1048576u, 0);
#ifdef TLAC_LAZY_FCN
  if (r == VNONE && VHASLAZY(v)) r = try_force_cap(v, 1048576u, 1);
#endif
  return r;
}

static void vhash128_rec(V v, uint64_t *h0, uint64_t *h1) {
  if (v == VNONE) { vhash_mix(h0, h1, 0x100u); return; }
  if (v == VOOT) { vhash_mix(h0, h1, 0x101u); return; }
#ifdef TLAC_LAZY_FCN
  while (VLAZYT(v) || VLAZYF(v)) {
    if (VLAZYT(v)) v = tl_lzt_force(v, 1);
    if (VLAZYF(v)) v = fcn_force(v);
  }
#endif
  switch (VK(v)) {
  case K_BOOL:
    vhash_mix(h0, h1, 1u);
    vhash_mix(h0, h1, v == VTRUE ? 1u : 0u);
    return;
  case K_INT:
    vhash_mix(h0, h1, 2u);
    vhash_mix(h0, h1, (uint64_t)ival(v));
    return;
  case K_STR: {
    vhash_mix(h0, h1, 3u);
    const char *s = str_name_acq(v & VIDX);
    vhash_str(h0, h1, s ? s : "");
    return;
  }
  case K_MV: {
    vhash_mix(h0, h1, 4u);
    uint32_t r = v & VIDX;
    vhash_str(h0, h1, r < nmvnames && mvnames[r] ? mvnames[r] : "");
    return;
  }
  case K_SET: {
    uint32_t n = VN(v), *d = VD(v);
    uint64_t s0 = 0, s1 = 0;
    for (uint32_t i = 0; i < n; i++) {
      uint64_t e0 = 0x243f6a8885a308d3ull, e1 = 0x13198a2e03707344ull;
      vhash128_rec(d[i], &e0, &e1);
      e0 = vhash_mix64(e0 ^ (e1 >> 31));
      e1 = vhash_mix64(e1 ^ (e0 * 0xc4ceb9fe1a85ec53ull));
      s0 += e0;
      s1 ^= e1;
    }
    vhash_mix(h0, h1, 5u);
    vhash_mix(h0, h1, n);
    vhash_mix(h0, h1, s0);
    vhash_mix(h0, h1, s1);
    return;
  }
  case K_FCN: {
    uint32_t n = VN(v), *k = fkeys(v), *x = fvals(v);
    vhash_mix(h0, h1, 6u);
    vhash_mix(h0, h1, n);
    for (uint32_t i = 0; i < n; i++) {
      vhash128_rec(k[i], h0, h1);
      vhash128_rec(x[i], h0, h1);
    }
    return;
  }
  case K_LAZY: {
    uint32_t sub = VSUB(v), n = VN(v), *a = VD(v);
    if (sub == L_ENUM) {
      uint64_t s0 = 0, s1 = 0, uniq = 0;
      if (n <= 32) {
        vh_pair_t ps[32];
        for (uint32_t i = 0; i < n; i++) {
          uint64_t e0 = 0x243f6a8885a308d3ull, e1 = 0x13198a2e03707344ull;
          vhash128_rec(a[i], &e0, &e1);
          e0 = vhash_mix64(e0 ^ (e1 >> 31));
          e1 = vhash_mix64(e1 ^ (e0 * 0xc4ceb9fe1a85ec53ull));
          int dup = 0;
          for (uint64_t j = 0; j < uniq; j++) {
            if (ps[j].e0 == e0 && ps[j].e1 == e1) { dup = 1; break; }
          }
          if (!dup) {
            ps[uniq++] = (vh_pair_t){e0, e1};
            s0 += e0;
            s1 ^= e1;
          }
        }
      } else {
        size_t tm = tmp_mark();
        if (tmp_top & 1u) (void)tmp_alloc(1);
        vh_pair_t *ps = (vh_pair_t *)tmp_alloc((size_t)n * (sizeof(vh_pair_t) / sizeof(V)));
        for (uint32_t i = 0; i < n; i++) {
          uint64_t e0 = 0x243f6a8885a308d3ull, e1 = 0x13198a2e03707344ull;
          vhash128_rec(a[i], &e0, &e1);
          e0 = vhash_mix64(e0 ^ (e1 >> 31));
          e1 = vhash_mix64(e1 ^ (e0 * 0xc4ceb9fe1a85ec53ull));
          ps[i] = (vh_pair_t){e0, e1};
        }
        qsort(ps, n, sizeof(vh_pair_t), vh_pair_cmp);
        for (uint32_t i = 0; i < n; i++) {
          if (i == 0 || ps[i].e0 != ps[i - 1].e0 || ps[i].e1 != ps[i - 1].e1) {
            uniq++;
            s0 += ps[i].e0;
            s1 ^= ps[i].e1;
          }
        }
        tmp_release(tm);
      }
      vhash_mix(h0, h1, 5u);
      vhash_mix(h0, h1, uniq);
      vhash_mix(h0, h1, s0);
      vhash_mix(h0, h1, s1);
      return;
    }
    V forced = vhash_try_force(v);
    if (forced != VNONE) {
      vhash128_rec(forced, h0, h1);
      return;
    }
    vhash_mix(h0, h1, 7u);
    vhash_mix(h0, h1, sub);
    vhash_mix(h0, h1, n);
    if ((sub == L_CUP || sub == L_CAP) && n == 2) {
      uint64_t a0 = 0x243f6a8885a308d3ull, a1 = 0x13198a2e03707344ull;
      uint64_t b0 = 0x243f6a8885a308d3ull, b1 = 0x13198a2e03707344ull;
      vhash128_rec(a[0], &a0, &a1);
      vhash128_rec(a[1], &b0, &b1);
      vhash_mix(h0, h1, a0 + b0);
      vhash_mix(h0, h1, a1 ^ b1);
    } else {
      for (uint32_t i = 0; i < n; i++) vhash128_rec(a[i], h0, h1);
    }
    return;
  }
  }
}

void tl_vhash128(V v, uint64_t *h0_out, uint64_t *h1_out) {
  uint64_t h0 = 0x84222325cbf29ce4ull;
  uint64_t h1 = 0x2d358dccaa6c78a5ull;
  vhash128_rec(v, &h0, &h1);
  h0 = vhash_mix64(h0 ^ (h1 >> 31) ^ (h1 << 33));
  h1 = vhash_mix64(h1 ^ (h0 * 0xc4ceb9fe1a85ec53ull));
  *h0_out = h0;
  *h1_out = h1;
}

void tl_unassigned(V *s, int nvars) {
  memset(s, 0xFF, (size_t)(2 * nvars) * sizeof(V));
}

V tl_merge(V f, V g) {
  if (VK(f) != K_FCN || VK(g) != K_FCN) tl_fail(75, "@@");
  TL_FORCE_LAZY(f); TL_FORCE_LAZY(g);
  uint32_t nf = VN(f), ng = VN(g);
  size_t m = tmp_mark();
  V *k = tmp_alloc(nf + ng), *v = tmp_alloc(nf + ng);
  size_t w = 0;
  uint32_t *fk = fkeys(f), *fv = fvals(f), *gk = fkeys(g), *gv = fvals(g);
  for (uint32_t i = 0; i < nf; i++) { k[w] = fk[i]; v[w++] = fv[i]; }
  for (uint32_t i = 0; i < ng; i++) {
    uint32_t pos;
    if (nf && (kmix(gk[i], fk[0]) || kmix(gk[i], fk[nf - 1]))) {
      uint32_t j = 0;
      while (j < nf && !veq(gk[i], fk[j])) j++;
      if (j < nf) continue;
    } else if (fcn_find(f, gk[i], &pos)) continue;
    k[w] = gk[i]; v[w++] = gv[i];
  }
  V r = mk_fcn(k, v, w);
  tmp_release(m);
  return r;
}

V tl_permutations(V s) {
  if (!can_enum(s)) tl_fail(255, "Permutations");
  s = set_force(s);
  uint32_t n = VN(s);
  if (n > 11) tl_fail(75 | TL_LOCAL, "Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.Value tlc2.module.TLC.Permutations(tlc2.value.impl.Value),\nbut it produced the following error:\nJava heap space");
  uint64_t total = 1;
  for (uint32_t i = 2; i <= n; i++) total *= i;
  size_t m = tmp_mark();
  V *out = tmp_alloc(total + 1), *vals = tmp_alloc(n + 1);
  uint32_t *perm = (uint32_t *)tmp_alloc(n + 1);
  for (uint32_t i = 0; i < n; i++) perm[i] = i;
  uint64_t w = 0;
  for (;;) {
    for (uint32_t i = 0; i < n; i++) vals[i] = VD(s)[perm[i]];
    out[w++] = mk_fcn(VD(s), vals, n);
    int64_t i = (int64_t)n - 2;
    while (i >= 0 && perm[i] > perm[i + 1]) i--;
    if (i < 0) break;
    int64_t j = (int64_t)n - 1;
    while (perm[j] < perm[i]) j--;
    uint32_t t = perm[i]; perm[i] = perm[j]; perm[j] = t;
    for (int64_t a = i + 1, b = (int64_t)n - 1; a < b; a++, b--) { t = perm[a]; perm[a] = perm[b]; perm[b] = t; }
  }
  V r = mk_set(out, w);
  tmp_release(m);
  return r;
}

static int nperms;
static V *perm_from, *perm_to, *perm_mv;
static uint8_t *perm_id;
static uint32_t perm_n, perm_mv_cap;
typedef struct { uint64_t cap; _Atomic uint64_t slot[]; } ptab_t;
static _Atomic(ptab_t *) *ptab;
#define PCACHE_CHUNKS 256u
static _Atomic(V *) *pcache;
static atomic_int *plk;
static uint64_t *pcnt;

static inline V perm_lookup_mv(int p, V v) {
  uint32_t r = v & VIDX;
  if (__builtin_expect(r < perm_mv_cap, 1)) return perm_mv[(uint64_t)p * perm_mv_cap + r];
  for (uint32_t i = 0; i < perm_n; i++) if (perm_from[i] == v) return perm_to[(uint64_t)p * perm_n + i];
  return v;
}

static V perm_apply(int p, V v);

static inline uint64_t phash(V v) { return ((uint64_t)v * 0x9e3779b97f4a7c15ull) >> 20; }

static void ptab_grow(int p) {
  ptab_t *o = atomic_load_explicit(&ptab[p], memory_order_relaxed);
  uint64_t ocap = o ? o->cap : 0, ncap = ocap ? ocap * 2 : 256;
  ptab_t *n = calloc(1, sizeof(ptab_t) + ncap * sizeof(uint64_t));
  if (!n) { perror("calloc"); exit(75); }
  n->cap = ncap;
  for (uint64_t i = 0; i < ocap; i++) {
    uint64_t x = atomic_load_explicit(&o->slot[i], memory_order_relaxed);
    if (!x) continue;
    uint64_t j = phash((V)((x >> 32) - 1)) & (ncap - 1);
    while (atomic_load_explicit(&n->slot[j], memory_order_relaxed)) j = (j + 1) & (ncap - 1);
    atomic_store_explicit(&n->slot[j], x, memory_order_relaxed);
  }
  atomic_store_explicit(&ptab[p], n, memory_order_release);
  if (o) tl_retire(o, sizeof(ptab_t) + ocap * sizeof(uint64_t));
}

static inline int ptab_find(ptab_t *tb, V v, V *r) {
  if (!tb) return 0;
  uint64_t key = (uint64_t)v + 1, j = phash(v) & (tb->cap - 1);
  for (;;) {
    uint64_t x = atomic_load_explicit(&tb->slot[j], memory_order_acquire);
    if (!x) return 0;
    if ((x >> 32) == key) { *r = (V)x; return 1; }
    j = (j + 1) & (tb->cap - 1);
  }
}

static V perm_compute(int p, V v) {
  switch (VK(v)) {
  case K_MV: return perm_lookup_mv(p, v);
  case K_SET: {
    uint32_t n = VN(v);
    size_t m = tmp_mark();
    V *e = tmp_alloc(n + 1);
    int same = 1;
    for (uint32_t i = 0; i < n; i++) { e[i] = perm_apply(p, VD(v)[i]); if (e[i] != VD(v)[i]) same = 0; }
    V r = same ? v : mk_set(e, n);
    tmp_release(m);
    return r;
  }
  case K_FCN: {
    TL_FORCE_LAZY(v);
    uint32_t n = VN(v), *vk = fkeys(v), *vv = fvals(v);
    size_t m = tmp_mark();
    V *k = tmp_alloc(n + 1), *w = tmp_alloc(n + 1);
    int same = 1;
    for (uint32_t i = 0; i < n; i++) {
      k[i] = perm_apply(p, vk[i]); w[i] = perm_apply(p, vv[i]);
      if (k[i] != vk[i] || w[i] != vv[i]) same = 0;
    }
    V r = same ? v : is_rec(v) ? mk_rec_f(rec_shape(v), w, n, is_reclit(v) ? 0u : F_FCN) : mk_fcn(k, w, n);
    tmp_release(m);
    return r;
  }
  case K_LAZY: {
    uint32_t sub = VSUB(v), n = VN(v), *a = VD(v);
#ifdef TLAC_LAZY_FCN
    if (sub == L_THUNK) return perm_apply(p, tl_lzt_force(v, 1));
#endif
    if (sub == L_NAT || sub == L_INT || sub == L_STRING || sub == L_ANY || sub == L_INTV) return v;
    size_t m = tmp_mark();
    V *e = tmp_alloc(n + 1);
    int same = 1;
    for (uint32_t i = 0; i < n; i++) {
      e[i] = perm_apply(p, a[i]);
      if (e[i] != a[i]) same = 0;
    }
    if (sub == L_ENUM) {
      for (uint32_t i = 1; i < n; i++) {
        V x = e[i];
        uint32_t j = i;
        while (j > 0 && e[j - 1] > x) { e[j] = e[j - 1]; j--; }
        e[j] = x;
      }
      same = 1;
      for (uint32_t i = 0; i < n; i++) if (e[i] != a[i]) { same = 0; break; }
    }
    V r = same ? v : mk_lazy(sub, e, n);
    tmp_release(m);
    return r;
  }
  default: return v;
  }
}

static V perm_apply(int p, V v) {
#ifdef TLAC_NOFAST
  return perm_compute(p, v);
#endif
#ifdef TLAC_LAZY_FCN
  if (VHASLAZY(v)) return perm_compute(p, v);
#endif
  if (__builtin_expect(perm_id[p], 0)) return v;
  uint32_t kd = VK(v);
  if (kd == K_BOOL || kd == K_INT || kd == K_STR) return v;
  if (kd == K_MV) return perm_lookup_mv(p, v);
  if (v & VT) return perm_compute(p, v);
  uint32_t rawk = v >> VKSHIFT, idx = v & VIDX;
  if (__builtin_expect(pcache && !(v & VT) && (rawk == K_SET || rawk == K_FCN || rawk == K_RS) && idx < (PCACHE_CHUNKS << 10), 1)) {
    uint32_t ck = rawk == K_SET ? 0u : rawk == K_FCN ? 1u : 2u;
    size_t slot = ((size_t)p * 3u + ck) * PCACHE_CHUNKS + (idx >> 10);
    V *ch = atomic_load_explicit(&pcache[slot], memory_order_acquire);
    if (__builtin_expect(ch != NULL, 1)) {
      V r = atomic_load_explicit((_Atomic V *)&ch[idx & 1023u], memory_order_acquire);
      if (__builtin_expect(r != 0, 1)) return r;
    }
    V r = perm_compute(p, v);
    if (__builtin_expect(!ch, 0)) {
      for (;;) {
        if (!atomic_exchange_explicit(&plk[p], 1, memory_order_acquire)) break;
        while (atomic_load_explicit(&plk[p], memory_order_relaxed)) CPU_RELAX();
      }
      ch = atomic_load_explicit(&pcache[slot], memory_order_relaxed);
      if (!ch) {
        ch = calloc(1024, sizeof(V));
        if (!ch) { perror("calloc"); exit(75); }
        atomic_store_explicit(&pcache[slot], ch, memory_order_release);
      }
      atomic_store_explicit(&plk[p], 0, memory_order_release);
    }
    atomic_store_explicit((_Atomic V *)&ch[idx & 1023u], r, memory_order_release);
    return r;
  }
  V r;
  if (ptab_find(atomic_load_explicit(&ptab[p], memory_order_acquire), v, &r)) return r;
  r = perm_compute(p, v);
  for (;;) {
    if (!atomic_exchange_explicit(&plk[p], 1, memory_order_acquire)) break;
    while (atomic_load_explicit(&plk[p], memory_order_relaxed)) CPU_RELAX();
  }
  ptab_t *tb = atomic_load_explicit(&ptab[p], memory_order_relaxed);
  V q;
  if (!ptab_find(tb, v, &q)) {
    if (!tb || (pcnt[p] + 1) * 4 > tb->cap * 3) { ptab_grow(p); tb = atomic_load_explicit(&ptab[p], memory_order_relaxed); }
    uint64_t j = phash(v) & (tb->cap - 1);
    while (atomic_load_explicit(&tb->slot[j], memory_order_relaxed)) j = (j + 1) & (tb->cap - 1);
    atomic_store_explicit(&tb->slot[j], (((uint64_t)v + 1) << 32) | r, memory_order_release);
    pcnt[p]++;
  }
  atomic_store_explicit(&plk[p], 0, memory_order_release);
  return r;
}

static uint64_t sym_ghash(const uint32_t *g, uint32_t n) {
  uint64_t h = 0xcbf29ce484222325ull;
  for (uint32_t i = 0; i < n; i++) { h ^= g[i]; h *= 0x100000001b3ull; }
  return h ? h : 1;
}

static int sym_gadd(uint32_t **gbuf, uint32_t *ng, uint32_t *gcap, uint32_t **htab, uint32_t *hcap, uint32_t n, const uint32_t *g) {
  uint64_t h = sym_ghash(g, n);
  uint32_t m = *hcap - 1, s = (uint32_t)h & m;
  while ((*htab)[s]) {
    uint32_t idx = (*htab)[s] - 1;
    if (memcmp(*gbuf + (size_t)idx * n, g, (size_t)n * sizeof(uint32_t)) == 0) return 0;
    s = (s + 1) & m;
  }
  if (*ng == *gcap) {
    *gcap = *gcap ? *gcap * 2 : 64;
    *gbuf = realloc(*gbuf, (size_t)(*gcap) * n * sizeof(uint32_t));
    if (!*gbuf) { perror("realloc"); exit(75); }
  }
  memcpy(*gbuf + (size_t)(*ng) * n, g, (size_t)n * sizeof(uint32_t));
  (*ng)++;
  (*htab)[s] = *ng;
  if (*ng * 4 > *hcap * 3) {
    uint32_t nc = *hcap * 2;
    uint32_t *nt = calloc(nc, sizeof(uint32_t));
    if (!nt) { perror("calloc"); exit(75); }
    for (uint32_t i = 0; i < *ng; i++) {
      uint32_t ns = (uint32_t)sym_ghash(*gbuf + (size_t)i * n, n) & (nc - 1);
      while (nt[ns]) ns = (ns + 1) & (nc - 1);
      nt[ns] = i + 1;
    }
    free(*htab);
    *htab = nt;
    *hcap = nc;
  }
  return 1;
}

void tl_sym_init(V perms) {
  perms = set_force(perms);
  uint32_t nraw = VN(perms);
  if (!nraw) return;
  size_t tot = 0;
  for (uint32_t p = 0; p < nraw; p++) {
    V f = VD(perms)[p];
    TL_FORCE_LAZY(f);
    if (VK(f) != K_FCN) tl_fail(75, "SYMMETRY set is not a set of functions");
    tot += VN(f);
  }
  if (!tot) return;
  V *dom = malloc(tot * sizeof(V));
  if (!dom) { perror("malloc"); exit(75); }
  uint32_t dn = 0;
  for (uint32_t p = 0; p < nraw; p++) {
    V f = VD(perms)[p];
    TL_FORCE_LAZY(f);
    uint32_t fn = VN(f);
    const V *fk = fkeys(f);
    for (uint32_t i = 0; i < fn; i++) {
      int dup = 0;
      for (uint32_t j = 0; j < dn; j++) if (veq(dom[j], fk[i])) { dup = 1; break; }
      if (!dup) dom[dn++] = fk[i];
    }
  }
  perm_n = dn;
  perm_from = malloc(perm_n * sizeof(V));
  if (!perm_from) { perror("malloc"); exit(75); }
  memcpy(perm_from, dom, perm_n * sizeof(V));
  free(dom);

  uint32_t *gbuf = NULL, ng = 0, gcap = 0;
  uint32_t hcap = 128;
  uint32_t *htab = calloc(hcap, sizeof(uint32_t));
  uint32_t *tmp = malloc(perm_n * sizeof(uint32_t));
  uint32_t *comp = malloc(perm_n * sizeof(uint32_t));
  uint8_t *seen = malloc(perm_n);
  if (!htab || !tmp || !comp || !seen) { perror("malloc"); exit(75); }

  for (uint32_t i = 0; i < perm_n; i++) tmp[i] = i;
  sym_gadd(&gbuf, &ng, &gcap, &htab, &hcap, perm_n, tmp);

  for (uint32_t p = 0; p < nraw; p++) {
    V f = VD(perms)[p];
    TL_FORCE_LAZY(f);
    uint32_t fn = VN(f);
    const V *fk = fkeys(f), *fv = fvals(f);
    for (uint32_t i = 0; i < perm_n; i++) tmp[i] = i;
    for (uint32_t a = 0; a < fn; a++) {
      uint32_t ki = UINT32_MAX, vi = UINT32_MAX;
      for (uint32_t j = 0; j < perm_n; j++) {
        if (ki == UINT32_MAX && veq(perm_from[j], fk[a])) ki = j;
        if (vi == UINT32_MAX && veq(perm_from[j], fv[a])) vi = j;
      }
      if (ki == UINT32_MAX || vi == UINT32_MAX) { free(gbuf); free(htab); free(tmp); free(comp); free(seen); tl_fail(75, "SYMMETRY function range is not a subset of its domain"); }
      tmp[ki] = vi;
    }
    memset(seen, 0, perm_n);
    for (uint32_t i = 0; i < perm_n; i++) {
      if (seen[tmp[i]]) { free(gbuf); free(htab); free(tmp); free(comp); free(seen); tl_fail(75, "SYMMETRY set contains a non-permutation"); }
      seen[tmp[i]] = 1;
    }
    sym_gadd(&gbuf, &ng, &gcap, &htab, &hcap, perm_n, tmp);
  }

  uint32_t ngens = ng;
  uint32_t lo = 1;
  while (lo < ng) {
    uint32_t hi = ng;
    for (uint32_t gi = 1; gi < ngens; gi++) {
      for (uint32_t ci = lo; ci < hi; ci++) {
        const uint32_t *gen = gbuf + (size_t)gi * perm_n;
        const uint32_t *cur = gbuf + (size_t)ci * perm_n;
        for (uint32_t i = 0; i < perm_n; i++) comp[i] = cur[gen[i]];
        sym_gadd(&gbuf, &ng, &gcap, &htab, &hcap, perm_n, comp);
      }
    }
    lo = hi;
  }

  nperms = (int)ng;
  ptab = calloc((size_t)nperms, sizeof(*ptab));
  if (nperms <= 128) pcache = calloc((size_t)nperms * 3u * PCACHE_CHUNKS, sizeof(*pcache));
  plk = calloc((size_t)nperms, sizeof(atomic_int));
  pcnt = calloc((size_t)nperms, sizeof(uint64_t));
  perm_to = malloc((uint64_t)nperms * perm_n * sizeof(V));
  perm_id = calloc((size_t)nperms, 1);
  for (int p = 0; p < nperms; p++) {
    const uint32_t *gp = gbuf + (size_t)p * perm_n;
    int id = 1;
    for (uint32_t i = 0; i < perm_n; i++) {
      V tv = perm_from[gp[i]];
      perm_to[(uint64_t)p * perm_n + i] = tv;
      if (tv != perm_from[i]) id = 0;
    }
    perm_id[p] = (uint8_t)id;
  }
  free(gbuf);
  free(htab);
  free(tmp);
  free(comp);
  free(seen);

  uint32_t mr = 0;
  int all_mv = 1;
  for (uint32_t i = 0; i < perm_n; i++) {
    if (VK(perm_from[i]) != K_MV) { all_mv = 0; break; }
    uint32_t r = perm_from[i] & VIDX;
    if (r + 1 > mr) mr = r + 1;
  }
#ifdef TLAC_NOFAST
  all_mv = 0;
#endif
  if (all_mv && mr > 0 && mr <= 4096) {
    perm_mv_cap = mr;
    perm_mv = malloc((uint64_t)nperms * perm_mv_cap * sizeof(V));
    for (int p = 0; p < nperms; p++) {
      for (uint32_t r = 0; r < perm_mv_cap; r++) perm_mv[(uint64_t)p * perm_mv_cap + r] = (K_MV << VKSHIFT) | r;
      for (uint32_t i = 0; i < perm_n; i++) perm_mv[(uint64_t)p * perm_mv_cap + (perm_from[i] & VIDX)] = perm_to[(uint64_t)p * perm_n + i];
    }
  }
}

int tl_sym_nperms(void) { return nperms; }

V tl_sym_perm_slow(int p, V v) { return perm_apply(p, v); }

#define SPFX_N 512u
#define SPFX_M (SPFX_N - 1u)
typedef struct { uint64_t k, mask; V b0, b1; } spfx_t;
static __thread spfx_t *spfx;

static inline int sym_prio(V v) {
  uint32_t k = VK(v);
  return k == K_SET ? 2 : k == K_FCN ? 1 : 0;
}

void tl_sym_canon(V *s) {
  int nv = tl_spec.nvars;
  if (nperms <= 0) return;
  int ord_buf[256], pr_buf[256];
  V best_buf[256];
  int *ord = nv <= 256 ? ord_buf : malloc((size_t)nv * sizeof(int));
  int *pr = nv <= 256 ? pr_buf : malloc((size_t)nv * sizeof(int));
  V *best = nv <= 256 ? best_buf : malloc((size_t)nv * sizeof(V));
  if (!ord || !pr || !best) { perror("malloc"); exit(75); }
  for (int i = 0; i < nv; i++) {
    int p = sym_prio(s[i]), j = i;
    while (j > 0 && pr[j - 1] > p) { ord[j] = ord[j - 1]; pr[j] = pr[j - 1]; j--; }
    ord[j] = i; pr[j] = p;
  }
  int cbuf[256];
  int *cands = nperms <= 256 ? cbuf : malloc((size_t)nperms * sizeof(int));
  if (!cands) { perror("malloc"); exit(75); }
  int nc = nperms;
  int oi = 0;
  int pfx_a = -1, pfx_b = -1;
  uint64_t pfx_key = 0;
  uint32_t pfx_slot = 0;
#ifdef TLAC_NOFAST
  if (0) {
#else
  if (nperms <= 64) {
#endif
    while (oi < nv) {
      int i = ord[oi];
      uint32_t kd = VK(s[i]);
      if (kd == K_BOOL || kd == K_INT || kd == K_STR) { best[i] = s[i]; oi++; continue; }
      if (pfx_a < 0) { pfx_a = oi++; continue; }
      pfx_b = oi;
      break;
    }
    if (pfx_b >= 0) {
      int ia = ord[pfx_a], ib = ord[pfx_b];
      pfx_key = ((uint64_t)s[ia] << 32) | s[ib];
      pfx_slot = (uint32_t)(((pfx_key * 0x9e3779b97f4a7c15ull) >> 55) & SPFX_M);
      if (spfx && spfx[pfx_slot].mask && spfx[pfx_slot].k == pfx_key) {
        best[ia] = spfx[pfx_slot].b0;
        best[ib] = spfx[pfx_slot].b1;
        nc = 0;
        for (uint64_t m = spfx[pfx_slot].mask; m; m &= m - 1) cands[nc++] = __builtin_ctzll(m);
        oi = pfx_b + 1;
      } else {
        for (int p = 0; p < nperms; p++) cands[p] = p;
        oi = pfx_a;
      }
    } else {
      for (int p = 0; p < nperms; p++) cands[p] = p;
      oi = pfx_a >= 0 ? pfx_a : nv;
    }
  } else {
    for (int p = 0; p < nperms; p++) cands[p] = p;
  }
  for (; oi < nv; oi++) {
    int i = ord[oi];
    V v0 = s[i];
    uint32_t kd = VK(v0);
    if (kd == K_BOOL || kd == K_INT || kd == K_STR) { best[i] = v0; continue; }
    if (nc == 1) { best[i] = perm_apply(cands[0], v0); goto pfx_chk; }
    V mn = UINT32_MAX;
    int n2 = 0;
    for (int k = 0; k < nc; k++) {
      int p = cands[k];
      V v = perm_apply(p, v0);
      if (v < mn) { mn = v; cands[0] = p; n2 = 1; }
      else if (v == mn) cands[n2++] = p;
    }
    best[i] = mn;
    nc = n2;
  pfx_chk:
    if (oi == pfx_b) {
      if (!spfx) {
        spfx = calloc(SPFX_N, sizeof(spfx_t));
        if (!spfx) { perror("calloc"); exit(75); }
      }
      uint64_t mask = 0;
      for (int k = 0; k < nc; k++) mask |= 1ull << cands[k];
      spfx[pfx_slot] = (spfx_t){pfx_key, mask, best[ord[pfx_a]], best[ord[pfx_b]]};
    }
  }
  if (cands != cbuf) free(cands);
  memcpy(s, best, (size_t)nv * sizeof(V));
  if (ord != ord_buf) free(ord);
  if (pr != pr_buf) free(pr);
  if (best != best_buf) free(best);
}

V tl_mbox(uint64_t m, const V *u, uint32_t n) {
  if (!m) return VEMPTY_SET;
  V e[64];
  uint32_t c = 0;
  while (m) {
    uint32_t i = (uint32_t)__builtin_ctzll(m);
    if (i >= n) break;
    e[c++] = u[i];
    m &= m - 1;
  }
  return mk_set_sorted(e, c);
}

V tl_norm_state_slow(V v) {
#ifdef TLAC_LAZY_FCN
  if (VLAZYT(v)) return tl_norm_state(tl_lzt_force(v, 1));
#endif
  uint32_t sub = VSUB(v);
  if (sub == L_INTV) return v;
#ifdef TLAC_ANY
  if (sub == L_ANY) return v;
#endif
  return set_force(v);
}

int veq_safe(V a, V b) {
  if (a == VNONE || b == VNONE) return a == b;
  if (a == b) {
#ifdef TLAC_LAZY_FCN
    if (VHASLAZY(a)) return 0;
#endif
#ifdef TLAC_ANY
    if (has_any(a)) return 0;
#endif
    return 1;
  }
#ifdef TLAC_LAZY_FCN
  if (VLAZYF(a) || VLAZYF(b)) return 0;
#endif
  uint32_t ka = VK(a), kb = VK(b);
  if (ka != kb || ka == K_LAZY) return 0;
  switch (ka) {
  case K_BOOL: case K_STR: case K_MV: return a == b;
  case K_INT: return ival(a) == ival(b);
  case K_SET: {
    uint32_t na = VN(a);
    if (na != VN(b)) return 0;
    for (uint32_t i = 0; i < na; i++) if (!veq_safe(VD(a)[i], VD(b)[i])) return 0;
    return 1;
  }
  case K_FCN: {
    uint32_t na = VN(a);
    if (na != VN(b)) return 0;
    uint32_t *ka_p = tl_fkeys(a), *kb_p = tl_fkeys(b), *xa = tl_fvals(a), *xb = tl_fvals(b);
    for (uint32_t i = 0; i < na; i++) if (!veq_safe(ka_p[i], kb_p[i]) || !veq_safe(xa[i], xb[i])) return 0;
    return 1;
  }
  default: return 0;
  }
}

static int lazy_small_ok(V v, uint32_t maxn) {
  if (VK(v) == K_SET) return VN(v) <= maxn;
  if (VK(v) != K_LAZY) return 0;
  uint32_t sub = VSUB(v), n = VN(v), *a = VD(v);
  switch (sub) {
  case L_INTV: return (uint64_t)ival(a[1]) - (uint64_t)ival(a[0]) < (uint64_t)maxn;
  case L_SUBSET: {
    if (!lazy_small_ok(a[0], 6u)) return 0;
    V b = set_force(a[0]);
    return VN(b) <= 6u && (1ull << VN(b)) <= (uint64_t)maxn;
  }
  case L_PROD: {
    uint64_t tot = 1;
    for (uint32_t i = 0; i < n; i++) {
      if (!lazy_small_ok(a[i], maxn)) return 0;
      uint32_t c = VN(set_force(a[i]));
      tot *= c;
      if (tot > (uint64_t)maxn) return 0;
    }
    return 1;
  }
  case L_FCNS: {
    if (!lazy_small_ok(a[0], 6u) || !lazy_small_ok(a[1], maxn)) return 0;
    uint32_t nd = VN(set_force(a[0])), nr = VN(set_force(a[1]));
    uint64_t tot = 1;
    for (uint32_t i = 0; i < nd; i++) { tot *= nr; if (tot > (uint64_t)maxn) return 0; }
    return 1;
  }
  case L_RCDS: {
    uint32_t nf = n / 2;
    uint64_t tot = 1;
    for (uint32_t i = 0; i < nf; i++) {
      if (!lazy_small_ok(a[nf + i], maxn)) return 0;
      tot *= VN(set_force(a[nf + i]));
      if (tot > (uint64_t)maxn) return 0;
    }
    return 1;
  }
  default: return 0;
  }
}

V tl_force_fin_lazy(V v) {
#ifdef TLAC_LAZY_FCN
  if (VLAZYT(v)) v = tl_lzt_force(v, 1);
#endif
  if (VK(v) != K_LAZY) return v;
  if (VSUB(v) == L_INTV) return v;
  if (is_fin(v)) return set_force(v);
  return v;
}

V tl_force_fin_deep(V v) {
#ifdef TLAC_LAZY_FCN
  if (VLAZYT(v)) v = tl_lzt_force(v, 1);
  if (VLAZYF(v)) {
    V d = lzf_dom(v);
    if (VK(d) == K_LAZY && VSUB(d) != L_INTV && is_fin(d)) d = set_force(d);
    if (VK(d) == K_SET) v = fcn_force(v);
    else return v;
  }
#endif
  uint32_t k = VK(v);
  if (k == K_LAZY) {
    if (VSUB(v) == L_INTV) return v;
    if (is_fin(v)) return set_force(v);
    return v;
  }
  if (k == K_SET) {
    uint32_t n = VN(v);
    if (!n) return v;
    int chg = 0;
    size_t m = tmp_mark();
    V *e = tmp_alloc(n);
    for (uint32_t i = 0; i < n; i++) {
      V o = VD(v)[i], nw = tl_force_fin_deep(o);
      e[i] = nw;
      if (nw != o) chg = 1;
    }
    V r = chg ? mk_set(e, n) : v;
    tmp_release(m);
    return r;
  }
  if (k == K_FCN) {
    uint32_t n = VN(v);
    if (!n) return v;
    int chg = 0;
    size_t m = tmp_mark();
    int rec = is_rec(v);
    uint32_t *vk = fkeys(v), *vv = fvals(v);
    V *nk = rec ? NULL : tmp_alloc(n), *nv = tmp_alloc(n);
    for (uint32_t i = 0; i < n; i++) {
      if (!rec) {
        nk[i] = tl_force_fin_deep(vk[i]);
        if (nk[i] != vk[i]) chg = 1;
      }
      nv[i] = tl_force_fin_deep(vv[i]);
      if (nv[i] != vv[i]) chg = 1;
    }
    V r = !chg ? v : rec ? mk_rec_f(rec_shape(v), nv, n, is_reclit(v) ? 0u : F_FCN) : mk_fcn(nk, nv, n);
    tmp_release(m);
    return r;
  }
  return v;
}

#ifdef TLAC_LAZY_FCN
V tl_lazy_dom_set(V v, uint32_t n) {
  V d = lzf_dom(v);
  if (VK(d) == K_LAZY) {
    if (!lazy_small_ok(d, n)) return VNONE;
    d = set_force(d);
  }
  if (VK(d) != K_SET || VN(d) != n) return VNONE;
  return d;
}

V tl_lazy_dom_force(V v, uint32_t n) {
  V d = lzf_dom(v);
  if (VK(d) == K_LAZY) {
    if (VSUB(d) == L_INTV || !is_fin(d)) return VNONE;
    d = set_force(d);
  }
  if (VK(d) != K_SET || VN(d) != n) return VNONE;
  return d;
}
#endif

V tl_munbox(V v, const V *u, uint32_t n) {
  if (VK(v) == K_LAZY) {
    uint32_t sub = VSUB(v), *a = VD(v);
    if (sub == L_ENUM) return VOOT;
    if (sub == L_CUP) {
      V m0 = tl_munbox(a[0], u, n);
      if (m0 == VOOT) return VOOT;
      V m1 = tl_munbox(a[1], u, n);
      if (m1 == VOOT) return VOOT;
      return m0 | m1;
    }
    if (sub == L_DIFF) {
      V m0 = tl_munbox(a[0], u, n);
      if (m0 == VOOT) return VOOT;
      V m1 = tl_munbox(a[1], u, n);
      if (m1 != VOOT) return m0 & ~m1;
      return VOOT;
    }
    if (sub == L_CAP) {
      V m0 = tl_munbox(a[0], u, n);
      V m1 = tl_munbox(a[1], u, n);
      if (m0 != VOOT && m1 != VOOT) return m0 & m1;
      return VOOT;
    }
    if (!lazy_small_ok(v, n)) return VOOT;
    v = set_force(v);
  }
  if (VK(v) != K_SET || VN(v) > n) return VOOT;
  uint64_t m = 0;
  for (uint32_t i = 0; i < VN(v); i++) {
    V x = VD(v)[i];
    uint32_t j = 0;
    while (j < n && !veq_safe(u[j], x)) j++;
    if (j == n) return VOOT;
    m |= 1ull << j;
  }
  return (V)m;
}

void tl_sort_univ(V *u, uint32_t n) {
  for (uint32_t i = 1; i < n; i++) {
    V x = u[i];
    uint32_t j = i;
    while (j > 0 && vcmp(u[j - 1], x) > 0) { u[j] = u[j - 1]; j--; }
    u[j] = x;
  }
}

_Noreturn void tl_oot(const char *var) {
  tl_fail(75, "%s was assigned a value outside the type derived from the invariants and then read in the same step", var);
}

int tl_lpos(V k, const V *u, uint32_t n) {
  if (VK(k) == K_LAZY) k = v_norm(k);
  uint32_t lo = 0, hi = n;
  while (lo < hi) {
    uint32_t mid = (lo + hi) >> 1;
    int c = vcmp_fast(u[mid], k);
    if (c == 0) return (int)mid;
    if (c < 0) lo = mid + 1; else hi = mid;
  }
  return -1;
}

#ifdef TLAC_COUNT
static const char *const cnt_kind[TLC_NK] = {"box", "unbox", "intern hit", "intern new", "transient", "fcn_apply", "rec_get", "set build", "set_mem", "seq op", "EXCEPT copy", "fcn build", "memo hit", "memo miss"};
typedef struct { const char *pre, *name; int kind; uint64_t n; } cnt_row;
static int cnt_cmp(const void *x, const void *y) {
  const cnt_row *a = x, *b = y;
  return a->n < b->n ? 1 : a->n > b->n ? -1 : 0;
}

void tl_cnt_report(uint64_t ns) {
  int nsite = tl_spec.nsites + tl_spec.nslots;
  size_t nc = (size_t)nsite * TLC_NK;
  uint64_t *t = calloc(nc, sizeof(uint64_t)), tot[TLC_NK] = {0};
  cnt_row *r = calloc(nc, sizeof(cnt_row));
  if (!t || !r) { perror("calloc"); exit(75); }
  for (int i = 0; i < NTHR; i++) if (cnt_thr[i]) for (size_t j = 0; j < nc; j++) t[j] += cnt_thr[i][j];
  size_t nr = 0;
  for (int st = 0; st < nsite; st++) {
    const char *pre = st < tl_spec.nsites ? "" : "var ", *name = st < tl_spec.nsites ? tl_spec.sitenames[st] : tl_spec.slotnames[st - tl_spec.nsites];
    for (int k = 0; k < TLC_NK; k++) {
      uint64_t n = t[(size_t)st * TLC_NK + k];
      if (!n) continue;
      tot[k] += n;
      size_t j = 0;
      while (j < nr && !(r[j].kind == k && r[j].pre == pre && !strcmp(r[j].name, name))) j++;
      if (j == nr) r[nr++] = (cnt_row){pre, name, k, 0};
      r[j].n += n;
    }
  }
  double d = ns ? (double)ns : 1.0;
  printf("Work counters (total, per distinct state):\n");
  for (int k = 0; k < TLC_NK; k++) printf("  %-12s %14llu %10.2f\n", cnt_kind[k], (unsigned long long)tot[k], (double)tot[k] / d);
  qsort(r, nr, sizeof(cnt_row), cnt_cmp);
  printf("Top sites (count, per distinct state, kind, site):\n");
  for (size_t j = 0; j < nr && j < 15; j++)
    printf("  %14llu %10.2f  %-12s %s%s\n", (unsigned long long)r[j].n, (double)r[j].n / d, cnt_kind[r[j].kind], r[j].pre, r[j].name);
  free(t);
  free(r);
}
#endif

void tl_init_atoms(const char *const *strs, const uint32_t *str_ranks, uint32_t nstr, const char *const *mvs, const uint32_t *mv_ranks, uint32_t nmv, V *at, uint32_t *mv_ix, uint32_t *str_ix) {
  for (uint32_t i = 0; i < nmv; i++) {
    uint32_t r = mv_ranks[i];
    V v = v_mv(r, mvs[i]);
    at[i] = v;
    mv_ix[r] = i;
  }
  for (uint32_t i = 0; i < nstr; i++) {
    const char *s = strs[i];
    uint32_t r = str_ranks[i];
    V v = v_str(r, s);
    at[nmv + i] = v;
    str_ix[r] = nmv + i;
    if (s[0] != '\0' && s[1] == '\0' && (unsigned char)s[0] < 128u)
      tl_chr[(unsigned char)s[0]] = v;
  }
}

void tl_const_eval(const uint32_t *prog, size_t n, const V *atoms, uint32_t natoms, V *out, size_t nout) {
  if (!n) return;
  V sbuf[256];
  V *st = sbuf;
  size_t sp = 0, cap = 256;
#define CO_PUSH(val) do { \
    if (sp == cap) { \
      size_t ncap = cap * 2; \
      V *ns = (st == sbuf) ? malloc(ncap * sizeof(V)) : realloc(st, ncap * sizeof(V)); \
      if (!ns) { if (st != sbuf) free(st); tl_fail(75, "out of memory"); } \
      if (st == sbuf) memcpy(ns, sbuf, sp * sizeof(V)); \
      st = ns; cap = ncap; \
    } \
    st[sp++] = (val); \
  } while (0)
  for (size_t pc = 0; pc < n; ) {
    uint32_t w = prog[pc++];
    uint32_t op = w & 0x1Fu, arg = w >> 5;
    switch (op) {
    case CO_BOOL0: CO_PUSH(VFALSE); break;
    case CO_BOOL1: CO_PUSH(VTRUE); break;
    case CO_EMPTY_SET: CO_PUSH(VEMPTY_SET); break;
    case CO_EMPTY_SEQ: CO_PUSH(VEMPTY_SEQ); break;
    case CO_INT_SM: {
      int64_t sv = (w & 0x80000000u) ? (int64_t)arg - (1ll << 27) : (int64_t)arg;
      CO_PUSH(v_int(sv));
      break;
    }
    case CO_INT64: {
      if (pc + 2 > n) goto bad;
      uint64_t u = (uint64_t)prog[pc] | ((uint64_t)prog[pc + 1] << 32);
      pc += 2;
      int64_t sv;
      memcpy(&sv, &u, sizeof sv);
      CO_PUSH(v_int(sv));
      break;
    }
    case CO_ATOM:
      if (arg >= natoms) goto bad;
      CO_PUSH(atoms[arg]);
      break;
    case CO_INTV: {
      if (pc + 2 > n) goto bad;
      int32_t lo, hi;
      memcpy(&lo, &prog[pc], 4);
      memcpy(&hi, &prog[pc + 1], 4);
      pc += 2;
      CO_PUSH(v_interval((int64_t)lo, (int64_t)hi));
      break;
    }
    case CO_USER_NAT: CO_PUSH(mk_lazy(L_NAT, NULL, 0)); break;
    case CO_USER_INT: CO_PUSH(mk_lazy(L_INT, NULL, 0)); break;
    case CO_USER_STR: CO_PUSH(mk_lazy(L_STRING, NULL, 0)); break;
    case CO_USER_ANY: CO_PUSH(mk_lazy(L_ANY, NULL, 0)); break;
    case CO_MK_SET: {
      size_t cnt = (size_t)arg;
      if (sp < cnt) goto bad;
      V r = mk_set(st + sp - cnt, cnt);
      sp -= cnt;
      CO_PUSH(r);
      break;
    }
    case CO_MK_SEQ: {
      size_t cnt = (size_t)arg;
      if (sp < cnt) goto bad;
      V r = mk_seq(st + sp - cnt, cnt);
      sp -= cnt;
      CO_PUSH(r);
      break;
    }
    case CO_MK_FCN: {
      size_t cnt = (size_t)arg, need = cnt * 2;
      if (sp < need) goto bad;
      V r = mk_fcn(st + sp - need, st + sp - cnt, cnt);
      sp -= need;
      CO_PUSH(r);
      break;
    }
    case CO_MK_REC: {
      size_t cnt = (size_t)arg, need = cnt * 2;
      if (sp < need) goto bad;
      V r = mk_rec_kv(st + sp - need, st + sp - cnt, cnt);
      sp -= need;
      CO_PUSH(r);
      break;
    }
    case CO_SET_SEQS:
      if (sp < 1) goto bad;
      st[sp - 1] = set_seqs(st[sp - 1]);
      break;
    case CO_SET_SUBSET:
      if (sp < 1) goto bad;
      st[sp - 1] = set_subset(st[sp - 1]);
      break;
    case CO_SET_UNION:
      if (sp < 2) goto bad;
      st[sp - 2] = set_union(st[sp - 2], st[sp - 1]);
      sp--;
      break;
    case CO_SET_INTER:
      if (sp < 2) goto bad;
      st[sp - 2] = set_inter(st[sp - 2], st[sp - 1]);
      sp--;
      break;
    case CO_SET_DIFF:
      if (sp < 2) goto bad;
      st[sp - 2] = set_diff(st[sp - 2], st[sp - 1]);
      sp--;
      break;
    case CO_SET_FCNS:
      if (sp < 2) goto bad;
      st[sp - 2] = set_fcns(st[sp - 2], st[sp - 1]);
      sp--;
      break;
    case CO_SET_PROD: {
      size_t cnt = (size_t)arg;
      if (sp < cnt) goto bad;
      V r = set_prod(st + sp - cnt, cnt);
      sp -= cnt;
      CO_PUSH(r);
      break;
    }
    case CO_SET_RCDS: {
      size_t cnt = (size_t)arg, need = cnt * 2;
      if (sp < need) goto bad;
      V r = set_rcds(st + sp - need, st + sp - cnt, cnt);
      sp -= need;
      CO_PUSH(r);
      break;
    }
    case CO_STORE:
      if (sp < 1 || (size_t)arg >= nout) goto bad;
      out[arg] = st[--sp];
      break;
    default:
      goto bad;
    }
  }
#undef CO_PUSH
  if (st != sbuf) free(st);
  return;
bad:
  if (st != sbuf) free(st);
  tl_fail(75, "corrupt constant program");
}

void tl_unchanged_set(const V *s0, V *s1, const uint16_t *slots, int n) {
  for (int i = 0; i < n; i++) {
    uint16_t idx = slots[i];
    s1[idx] = s0[idx];
  }
}

void tl_unchanged_clr(V *s1, const uint16_t *slots, int n) {
  for (int i = 0; i < n; i++) s1[slots[i]] = VNONE;
}

int tl_unchanged_chk(const V *s0, V *s1, const uint16_t *slots, int n, uint64_t *mask) {
  uint64_t m = 0;
  for (int i = 0; i < n; i++) {
    uint16_t idx = slots[i];
    if (s1[idx] == VNONE) {
      s1[idx] = s0[idx];
      m |= 1ull << i;
    } else if (!veq(s1[idx], s0[idx])) {
      while (m) {
        int j = __builtin_ctzll(m);
        s1[slots[j]] = VNONE;
        m &= m - 1;
      }
      return 0;
    }
  }
  *mask = m;
  return 1;
}

void tl_unchanged_undo(V *s1, const uint16_t *slots, uint64_t mask) {
  while (mask) {
    int j = __builtin_ctzll(mask);
    s1[slots[j]] = VNONE;
    mask &= mask - 1;
  }
}
