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
#include <fcntl.h>
#include <errno.h>
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <wmmintrin.h>
#define HAVE_X86_AES 1
#endif

#define NV (tl_spec.nvars)
#define NS (tl_spec.nslots)
#define NW (tl_spec.nwords)
#define LIVE (tl_spec.nlive > 0)
static int NT;
static uint32_t *states;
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
#define FPCHUNK 256u
typedef struct { uint64_t a, b; } k128_t;
typedef struct { uint64_t cap, cnt; void *tab; uint8_t *fp; uint8_t has_zero, is_mmap; } __attribute__((aligned(64))) part_t;
static part_t *parts;
static uint32_t NPART, PMASK, PMWORDS, PSHIFT;
typedef struct rblk { struct rblk *next; uint32_t n, pad; uint32_t data[]; } rblk_t;
typedef struct rslab { struct rslab *next; uint8_t *base; size_t size; } rslab_t;
typedef struct {
  rblk_t **head, **tail;
  uint64_t *mask;
  rslab_t *slabs, *cur_slab;
  size_t slab_off, blk_bytes;
  uint32_t *out_w, *out_par;
  uint64_t *out_par64;
  uint32_t out_n, out_cap;
} __attribute__((aligned(64))) tpool_t;
static tpool_t *tpools;
static uint32_t *act_parts;
typedef struct { _Atomic uint32_t cur; uint32_t hi; } __attribute__((aligned(64))) hslice_t;
static hslice_t *hslices;
static uint64_t lvl_chunk;
static _Atomic int scatter_full;
static size_t scatter_thr_lim;
static uint32_t RBLK_BYTES, RBLK_CAP, REW;
static int RADIX;
typedef struct { uint64_t cap; _Atomic uint8_t *fp; _Atomic uint32_t tab[]; } vtab_t;
typedef struct { atomic_int lk; _Atomic(vtab_t *) vt; uint64_t cnt; } __attribute__((aligned(64))) shard_t;
static shard_t shards[NSHARD];
typedef struct { uint64_t gen; } __attribute__((aligned(64))) tstat_t;
static tstat_t *tstat;
static __thread int tid;
static __thread uint64_t head_ix;
static __thread uint64_t cur_succ;
static __thread int in_search;
static int SW, ES;
static uint64_t ninit, *sbits, *eix;
typedef struct { uint32_t *p; uint64_t n, cap; } elog_t;
static elog_t *elogs;
static __thread uint64_t cur_rec;
static int ALL_TYPED;
#define NONE 0xFFFFFFFFu
static int FP;
static uint64_t fpk0, fpk1;
typedef struct {
  uint64_t cnt, ram_cap, ram_n;
  uint32_t *ram_st;
  uint64_t *ram_par;
  _Atomic int sf;
  int tf;
} fplvl_t;
static fplvl_t *flvls;
static uint32_t lvl, wl, lvcap, fp_evict_ix;
static _Atomic uint64_t nnext;
static atomic_int fp_fd_lk;
static const char *fpdir;
static uint64_t fp_ram_used, fp_ram_lim;
static __thread uint32_t *rbuf;
typedef struct { _Atomic uint64_t best; int64_t ref; uint32_t lev; uint32_t *w; } max_t;
static max_t *mx;
static int NMAX, mxdone;
static volatile sig_atomic_t bfsdone;
static atomic_int mxlk;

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

static void *alloc_zero(size_t bytes, uint8_t *is_mmap) {
  if (bytes >= (256u << 10)) {
    void *p = mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) { perror("mmap"); exit(75); }
#ifdef MADV_HUGEPAGE
    madvise(p, bytes, MADV_HUGEPAGE);
#endif
    *is_mmap = 1;
    return p;
  }
  void *p = calloc(1, bytes);
  if (!p) { perror("calloc"); exit(75); }
  *is_mmap = 0;
  return p;
}

static void free_zero(void *p, size_t bytes, uint8_t is_mmap) {
  if (!p) return;
  if (is_mmap) munmap(p, bytes);
  else free(p);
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

static inline uint64_t shash(const uint32_t *s) {
  if (NW == 2) return mix64((uint64_t)s[0] | ((uint64_t)s[1] << 32));
  if (NW == 1) return mix64((uint64_t)s[0]);
  if (NW == 4) return shash128((uint64_t)s[0] | ((uint64_t)s[1] << 32), (uint64_t)s[2] | ((uint64_t)s[3] << 32));
  if (NW == 3) return shash128((uint64_t)s[0] | ((uint64_t)s[1] << 32), (uint64_t)s[2]);
  uint64_t h = 0x84222325cbf29ce4ull;
  int i = 0;
  for (; i + 1 < NW; i += 2) {
    uint64_t w = (uint64_t)s[i] | ((uint64_t)s[i + 1] << 32);
    h = (h ^ w) * 0x9e3779b97f4a7c15ull;
    h ^= h >> 31;
  }
  if (i < NW) {
    h = (h ^ s[i]) * 0x9e3779b97f4a7c15ull;
    h ^= h >> 31;
  }
  h ^= h >> 33;
  h *= 0xff51afd7ed558ccdull;
  h ^= h >> 33;
  h *= 0xc4ceb9fe1a85ec53ull;
  return h ^ (h >> 33);
}

static inline size_t part_bytes_for(uint64_t cap) {
  if (!cap) return 0;
  if (NW == 1) return (size_t)cap * 4;
  if (NW == 2) return (size_t)cap * 8;
  if (NW <= 4) return (size_t)cap * 16;
  return (size_t)cap * ((size_t)NW * 4 + 1);
}

static void part_grow(part_t *pt) {
  uint64_t ocap = pt->cap, ncap = ocap ? ocap * 2 : 64;
  uint64_t nmask = ncap - 1;
  uint8_t nmm = 0;
  void *nt = alloc_zero(part_bytes_for(ncap), &nmm);
  if (NW == 1) {
    uint32_t *o = (uint32_t *)pt->tab, *n = (uint32_t *)nt;
    for (uint64_t i = 0; i < ocap; i++) {
      uint32_t k = o[i];
      if (!k) continue;
      uint64_t j = mix64((uint64_t)k) & nmask;
      while (n[j]) j = (j + 1) & nmask;
      n[j] = k;
    }
  } else if (NW == 2) {
    uint64_t *o = (uint64_t *)pt->tab, *n = (uint64_t *)nt;
    for (uint64_t i = 0; i < ocap; i++) {
      uint64_t k = o[i];
      if (!k) continue;
      uint64_t j = mix64(k) & nmask;
      while (n[j]) j = (j + 1) & nmask;
      n[j] = k;
    }
  } else if (NW <= 4) {
    k128_t *o = (k128_t *)pt->tab, *n = (k128_t *)nt;
    for (uint64_t i = 0; i < ocap; i++) {
      k128_t k = o[i];
      if (!(k.a | k.b)) continue;
      uint64_t j = shash128(k.a, k.b) & nmask;
      while (n[j].a | n[j].b) j = (j + 1) & nmask;
      n[j] = k;
    }
  } else {
    uint32_t *ok = (uint32_t *)pt->tab, *nk = (uint32_t *)nt;
    uint8_t *of = pt->fp, *nf = (uint8_t *)(nk + ncap * (uint64_t)NW);
    for (uint64_t i = 0; i < ocap; i++) {
      uint8_t f = of[i];
      if (!f) continue;
      const uint32_t *w = ok + i * (uint64_t)NW;
      uint64_t j = shash(w) & nmask;
      while (nf[j]) j = (j + 1) & nmask;
      memcpy(nk + j * (uint64_t)NW, w, (size_t)NW * 4);
      nf[j] = f;
    }
    pt->fp = nf;
  }
  free_zero(pt->tab, part_bytes_for(ocap), pt->is_mmap);
  pt->tab = nt;
  pt->cap = ncap;
  pt->is_mmap = nmm;
}

static inline int part_insert_one(part_t *pt, const uint32_t *w, uint64_t h) {
  if (NW == 0) { if (pt->has_zero) return 0; pt->has_zero = 1; pt->cnt++; return 1; }
  if (NW == 1) {
    uint32_t k = w[0];
    if (!k) { if (pt->has_zero) return 0; pt->has_zero = 1; pt->cnt++; return 1; }
    if ((pt->cnt + 1) * 4 > pt->cap * 3) part_grow(pt);
    uint64_t mask = pt->cap - 1, j = h & mask;
    uint32_t *tab = (uint32_t *)pt->tab;
    for (;;) {
      uint32_t e = tab[j];
      if (!e) { tab[j] = k; pt->cnt++; return 1; }
      if (e == k) return 0;
      j = (j + 1) & mask;
    }
  }
  if (NW == 2) {
    uint64_t k = (uint64_t)w[0] | ((uint64_t)w[1] << 32);
    if (!k) { if (pt->has_zero) return 0; pt->has_zero = 1; pt->cnt++; return 1; }
    if ((pt->cnt + 1) * 4 > pt->cap * 3) part_grow(pt);
    uint64_t mask = pt->cap - 1, j = h & mask;
    uint64_t *tab = (uint64_t *)pt->tab;
    for (;;) {
      uint64_t e = tab[j];
      if (!e) { tab[j] = k; pt->cnt++; return 1; }
      if (e == k) return 0;
      j = (j + 1) & mask;
    }
  }
  if (NW <= 4) {
    uint64_t a = (uint64_t)w[0] | ((uint64_t)w[1] << 32);
    uint64_t b = NW == 4 ? ((uint64_t)w[2] | ((uint64_t)w[3] << 32)) : (uint64_t)w[2];
    if (!(a | b)) { if (pt->has_zero) return 0; pt->has_zero = 1; pt->cnt++; return 1; }
    if ((pt->cnt + 1) * 4 > pt->cap * 3) part_grow(pt);
    uint64_t mask = pt->cap - 1, j = h & mask;
    k128_t *tab = (k128_t *)pt->tab;
    for (;;) {
      k128_t e = tab[j];
      if (!(e.a | e.b)) { tab[j] = (k128_t){a, b}; pt->cnt++; return 1; }
      if (e.a == a && e.b == b) return 0;
      j = (j + 1) & mask;
    }
  }
  if ((pt->cnt + 1) * 4 > pt->cap * 3) part_grow(pt);
  uint64_t mask = pt->cap - 1, j = h & mask;
  uint8_t f = (uint8_t)(0x80u | ((h >> 44) & 0x7Fu));
  uint32_t *tab = (uint32_t *)pt->tab;
  uint8_t *fp = pt->fp;
  for (;;) {
    uint8_t x = fp[j];
    if (!x) { memcpy(tab + j * (uint64_t)NW, w, (size_t)NW * 4); fp[j] = f; pt->cnt++; return 1; }
    if (x == f && memcmp(tab + j * (uint64_t)NW, w, (size_t)NW * 4) == 0) return 0;
    j = (j + 1) & mask;
  }
}

static rblk_t *tpool_alloc_blk(tpool_t *tp) {
  rslab_t *s = tp->cur_slab;
  if (!s || tp->slab_off + RBLK_BYTES > s->size) {
    if (s && s->next) {
      tp->cur_slab = s->next;
      tp->slab_off = 0;
      s = tp->cur_slab;
    } else {
      size_t sz = s ? s->size * 2 : ((size_t)1 << 20);
      if (sz > ((size_t)8 << 20)) sz = (size_t)8 << 20;
      while (sz < (size_t)RBLK_BYTES * 8) sz *= 2;
      rslab_t *ns = malloc(sizeof(rslab_t));
      if (!ns) { perror("malloc"); exit(75); }
      ns->next = NULL;
      ns->size = sz;
      ns->base = mmap(NULL, sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
      if (ns->base == MAP_FAILED) { perror("mmap"); exit(75); }
#ifdef MADV_HUGEPAGE
      madvise(ns->base, sz, MADV_HUGEPAGE);
#endif
      if (s) s->next = ns;
      else tp->slabs = ns;
      tp->cur_slab = ns;
      tp->slab_off = 0;
      s = ns;
    }
  }
  rblk_t *b = (rblk_t *)(s->base + tp->slab_off);
  tp->slab_off += RBLK_BYTES;
  tp->blk_bytes += RBLK_BYTES;
  if (__builtin_expect(tp->blk_bytes >= scatter_thr_lim, 0))
    atomic_store_explicit(&scatter_full, 1, memory_order_relaxed);
  b->next = NULL;
  b->n = 0;
  return b;
}

static inline void radix_push(tpool_t *tp, const uint32_t *w, uint32_t par) {
  uint64_t h = shash(w);
  uint32_t p = (uint32_t)(h >> PSHIFT) & PMASK;
  rblk_t *b = tp->tail[p];
  if (__builtin_expect(!b || b->n == RBLK_CAP, 0)) {
    rblk_t *nb = tpool_alloc_blk(tp);
    if (b) b->next = nb;
    else { tp->head[p] = nb; tp->mask[p >> 6] |= 1ull << (p & 63); }
    tp->tail[p] = b = nb;
  }
  uint32_t *dst = b->data + (size_t)b->n++ * REW;
  if (NW == 2) { dst[0] = w[0]; dst[1] = w[1]; dst[2] = par; }
  else if (NW == 4) { dst[0] = w[0]; dst[1] = w[1]; dst[2] = w[2]; dst[3] = w[3]; dst[4] = par; }
  else if (NW == 1) { dst[0] = w[0]; dst[1] = par; }
  else if (NW == 3) { dst[0] = w[0]; dst[1] = w[1]; dst[2] = w[2]; dst[3] = par; }
  else { if (NW) memcpy(dst, w, (size_t)NW * 4); dst[NW] = par; }
}

static inline uint64_t vtab_bytes(uint64_t cap) { return sizeof(vtab_t) + cap * (sizeof(uint32_t) + 1); }

static inline int st_eq(const uint32_t *a, const uint32_t *b) {
  if (NW == 1) return a[0] == b[0];
  if (NW == 2) return a[0] == b[0] && a[1] == b[1];
  if (NW == 3) return a[0] == b[0] && a[1] == b[1] && a[2] == b[2];
  if (NW == 4) return a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3];
  return memcmp(a, b, (size_t)NW * 4) == 0;
}

static void shard_grow(shard_t *sh) {
  vtab_t *o = atomic_load_explicit(&sh->vt, memory_order_relaxed);
  uint64_t ocap = o ? o->cap : 0;
  uint64_t ncap = ocap ? ocap * 2 : 128;
  vtab_t *n = calloc(1, vtab_bytes(ncap));
  if (!n) { perror("calloc"); exit(75); }
  n->cap = ncap;
  n->fp = (_Atomic uint8_t *)(n->tab + ncap);
  for (uint64_t i = 0; i < ocap; i++) {
    uint8_t f = atomic_load_explicit(&o->fp[i], memory_order_relaxed);
    if (!f) continue;
    uint32_t e = atomic_load_explicit(&o->tab[i], memory_order_relaxed);
    uint64_t h = shash(states + (uint64_t)(e - 1) * NW), j = h & (ncap - 1);
    while (atomic_load_explicit(&n->fp[j], memory_order_relaxed)) j = (j + 1) & (ncap - 1);
    atomic_store_explicit(&n->tab[j], e, memory_order_relaxed);
    atomic_store_explicit(&n->fp[j], f, memory_order_relaxed);
  }
  atomic_store_explicit(&sh->vt, n, memory_order_release);
  if (o) tl_retire(o, vtab_bytes(ocap));
}

static inline int64_t vprobe(vtab_t *tb, const uint32_t *s, uint64_t h, uint64_t *slot) {
  uint64_t mask = tb->cap - 1, j = h & mask;
  uint8_t f = (uint8_t)(0x80u | (h >> 57));
  for (;;) {
    uint8_t x = atomic_load_explicit(&tb->fp[j], memory_order_acquire);
    if (!x) { *slot = j; return -1; }
    if (x == f) {
      uint32_t e = atomic_load_explicit(&tb->tab[j], memory_order_relaxed);
      if (st_eq(states + (uint64_t)(e - 1) * NW, s)) return (int64_t)e - 1;
    }
    j = (j + 1) & mask;
  }
}

static int64_t insert_locked(const uint32_t *s, uint64_t h, uint32_t par, int *isnew) {
  uint8_t f = (uint8_t)(0x80u | (h >> 57));
  shard_t *sh = &shards[(h >> 40) & (NSHARD - 1)];
  vtab_t *tb = atomic_load_explicit(&sh->vt, memory_order_relaxed);
  if (!tb || (sh->cnt + 1) * 5 > tb->cap * 4) { shard_grow(sh); tb = atomic_load_explicit(&sh->vt, memory_order_relaxed); }
  uint64_t j;
  int64_t r = vprobe(tb, s, h, &j);
  if (r >= 0) { *isnew = 0; return r; }
  uint64_t idx = atomic_fetch_add_explicit(&nstates, 1, memory_order_relaxed);
  if (idx >= 0xFFFFFFFEu) tl_fail(75, "state table full");
  memcpy(states + idx * NW, s, (size_t)NW * 4);
  parent[idx] = par;
  atomic_store_explicit(&tb->tab[j], (uint32_t)(idx + 1), memory_order_relaxed);
  atomic_store_explicit(&tb->fp[j], f, memory_order_release);
  sh->cnt++;
  *isnew = 1;
  return (int64_t)idx;
}

static int64_t insert(const uint32_t *s, uint32_t par, int *isnew) {
  uint64_t h = shash(s);
  uint32_t k = (uint32_t)((h >> 40) & (NSHARD - 1));
  vtab_t *tb = atomic_load_explicit(&shards[k].vt, memory_order_acquire);
  if (tb) {
    uint64_t slot;
    int64_t r = vprobe(tb, s, h, &slot);
    if (r >= 0) { *isnew = 0; return r; }
  }
  lock(&shards[k].lk);
  int64_t r = insert_locked(s, h, par, isnew);
  unlock(&shards[k].lk);
  return r;
}

#ifdef HAVE_X86_AES
static int fp_use_aes;
static __m128i aes_rk[11];

__attribute__((target("aes")))
static inline __m128i aes_exp(__m128i k, __m128i kg) {
  kg = _mm_shuffle_epi32(kg, 0xFF);
  k = _mm_xor_si128(k, _mm_slli_si128(k, 4));
  k = _mm_xor_si128(k, _mm_slli_si128(k, 4));
  k = _mm_xor_si128(k, _mm_slli_si128(k, 4));
  return _mm_xor_si128(k, kg);
}

__attribute__((target("aes")))
static void aes128_init(void) {
  __m128i k = _mm_set_epi64x((long long)fpk1, (long long)fpk0);
  aes_rk[0] = k;
  aes_rk[1] = k = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x01));
  aes_rk[2] = k = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x02));
  aes_rk[3] = k = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x04));
  aes_rk[4] = k = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x08));
  aes_rk[5] = k = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x10));
  aes_rk[6] = k = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x20));
  aes_rk[7] = k = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x40));
  aes_rk[8] = k = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x80));
  aes_rk[9] = k = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x1B));
  aes_rk[10] = aes_exp(k, _mm_aeskeygenassist_si128(k, 0x36));
}

__attribute__((target("aes")))
static inline __m128i aes128_enc(__m128i x) {
  x = _mm_xor_si128(x, aes_rk[0]);
  x = _mm_aesenc_si128(x, aes_rk[1]);
  x = _mm_aesenc_si128(x, aes_rk[2]);
  x = _mm_aesenc_si128(x, aes_rk[3]);
  x = _mm_aesenc_si128(x, aes_rk[4]);
  x = _mm_aesenc_si128(x, aes_rk[5]);
  x = _mm_aesenc_si128(x, aes_rk[6]);
  x = _mm_aesenc_si128(x, aes_rk[7]);
  x = _mm_aesenc_si128(x, aes_rk[8]);
  x = _mm_aesenc_si128(x, aes_rk[9]);
  return _mm_aesenclast_si128(x, aes_rk[10]);
}

__attribute__((target("aes")))
static void fp_hash128_aes(const uint32_t *s, uint64_t out[2]) {
  __m128i st;
  if (NW <= 4) {
    uint64_t w0 = 0, w1 = 0;
    if (NW == 2) w0 = (uint64_t)s[0] | ((uint64_t)s[1] << 32);
    else if (NW == 4) { w0 = (uint64_t)s[0] | ((uint64_t)s[1] << 32); w1 = (uint64_t)s[2] | ((uint64_t)s[3] << 32); }
    else if (NW == 1) w0 = s[0];
    else if (NW == 3) { w0 = (uint64_t)s[0] | ((uint64_t)s[1] << 32); w1 = s[2]; }
    st = aes128_enc(_mm_set_epi64x((long long)w1, (long long)w0));
  } else {
    st = _mm_set_epi64x((long long)(uint64_t)NW, 0);
    int i = 0;
    for (; i + 3 < NW; i += 4) {
      __m128i blk = _mm_loadu_si128((const __m128i *)(s + i));
      st = aes128_enc(_mm_xor_si128(st, blk));
    }
    if (i < NW) {
      uint32_t tail[4] = {0, 0, 0, 0};
      for (int j = 0; i + j < NW; j++) tail[j] = s[i + j];
      st = aes128_enc(_mm_xor_si128(st, _mm_loadu_si128((const __m128i *)tail)));
    }
  }
  uint64_t h0 = (uint64_t)_mm_cvtsi128_si64(st);
  uint64_t h1 = (uint64_t)_mm_cvtsi128_si64(_mm_srli_si128(st, 8));
  out[0] = h0 ? h0 : 1;
  out[1] = h1;
}
#endif

#define ROTL(x, b) (((x) << (b)) | ((x) >> (64 - (b))))
#define SIPROUND do { v0 += v1; v1 = ROTL(v1, 13); v1 ^= v0; v0 = ROTL(v0, 32); v2 += v3; v3 = ROTL(v3, 16); v3 ^= v2; \
                      v0 += v3; v3 = ROTL(v3, 21); v3 ^= v0; v2 += v1; v1 = ROTL(v1, 17); v1 ^= v2; v2 = ROTL(v2, 32); } while (0)

static void fp_hash128_sip(const uint32_t *s, uint64_t out[2]) {
  const uint8_t *p = (const uint8_t *)s;
  size_t len = (size_t)NW * 4;
  uint64_t v0 = fpk0 ^ 0x736f6d6570736575ull, v1 = fpk1 ^ 0x646f72616e646f6dull ^ 0xee;
  uint64_t v2 = fpk0 ^ 0x6c7967656e657261ull, v3 = fpk1 ^ 0x7465646279746573ull;
  size_t i = 0;
  for (; i + 8 <= len; i += 8) {
    uint64_t m = 0;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    memcpy(&m, p + i, 8);
#else
    for (int j = 0; j < 8; j++) m |= (uint64_t)p[i + j] << (8 * j);
#endif
    v3 ^= m;
    SIPROUND; SIPROUND;
    v0 ^= m;
  }
  uint64_t b = (uint64_t)len << 56;
  for (size_t j = 0; i + j < len; j++) b |= (uint64_t)p[i + j] << (8 * j);
  v3 ^= b;
  SIPROUND; SIPROUND;
  v0 ^= b;
  v2 ^= 0xee;
  SIPROUND; SIPROUND; SIPROUND; SIPROUND;
  uint64_t h0 = v0 ^ v1 ^ v2 ^ v3;
  v1 ^= 0xdd;
  SIPROUND; SIPROUND; SIPROUND; SIPROUND;
  out[0] = h0 ? h0 : 1;
  out[1] = v0 ^ v1 ^ v2 ^ v3;
}

static void fp_hash_init(void) {
#ifdef HAVE_X86_AES
  __builtin_cpu_init();
  fp_use_aes = __builtin_cpu_supports("aes") != 0;
  if (fp_use_aes) aes128_init();
#endif
}

static inline void fp_hash128(const uint32_t *s, uint64_t out[2]) {
#ifdef HAVE_X86_AES
  if (__builtin_expect(fp_use_aes, 1)) { fp_hash128_aes(s, out); return; }
#endif
  fp_hash128_sip(s, out);
}

static void fppart_grow(part_t *pt) {
  uint64_t ocap = pt->cap, ncap = ocap ? ocap * 2 : 64;
  uint64_t nmask = ncap - 1;
  uint8_t nmm = 0;
  k128_t *nt = (k128_t *)alloc_zero((size_t)ncap * 16, &nmm);
  k128_t *ot = (k128_t *)pt->tab;
  for (uint64_t i = 0; i < ocap; i++) {
    k128_t e = ot[i];
    if (!e.a) continue;
    uint64_t j = e.b & nmask;
    while (nt[j].a) j = (j + 1) & nmask;
    nt[j] = e;
  }
  free_zero(ot, (size_t)ocap * 16, pt->is_mmap);
  pt->tab = nt;
  pt->cap = ncap;
  pt->is_mmap = nmm;
}

static inline int fppart_insert(part_t *pt, uint64_t h0, uint64_t h1) {
  if (__builtin_expect((pt->cnt + 1) * 4 > pt->cap * 3, 0)) fppart_grow(pt);
  uint64_t mask = pt->cap - 1, j = h1 & mask;
  k128_t *tab = (k128_t *)pt->tab;
  for (;;) {
    k128_t e = tab[j];
    if (!e.a) { tab[j] = (k128_t){h0, h1}; pt->cnt++; return 1; }
    if (e.a == h0 && e.b == h1) return 0;
    j = (j + 1) & mask;
  }
}

static inline void fp_radix_push(tpool_t *tp, const uint32_t *w, uint64_t par) {
  uint64_t h[2];
  fp_hash128(w, h);
  uint32_t p = (uint32_t)(h[1] >> PSHIFT) & PMASK;
  rblk_t *b = tp->tail[p];
  if (__builtin_expect(!b || b->n == RBLK_CAP, 0)) {
    rblk_t *nb = tpool_alloc_blk(tp);
    if (b) b->next = nb;
    else { tp->head[p] = nb; tp->mask[p >> 6] |= 1ull << (p & 63); }
    tp->tail[p] = b = nb;
  }
  uint32_t *dst = b->data + (size_t)b->n++ * REW;
  if (NW == 2) { dst[0] = w[0]; dst[1] = w[1]; }
  else if (NW == 4) { dst[0] = w[0]; dst[1] = w[1]; dst[2] = w[2]; dst[3] = w[3]; }
  else if (NW == 1) { dst[0] = w[0]; }
  else if (NW == 3) { dst[0] = w[0]; dst[1] = w[1]; dst[2] = w[2]; }
  else if (NW) memcpy(dst, w, (size_t)NW * 4);
  dst[NW] = (uint32_t)par;
  dst[NW + 1] = (uint32_t)(par >> 32);
  dst[NW + 2] = (uint32_t)h[0];
  dst[NW + 3] = (uint32_t)(h[0] >> 32);
  dst[NW + 4] = (uint32_t)h[1];
  dst[NW + 5] = (uint32_t)(h[1] >> 32);
}

static void fp_io(int w, int fd, void *buf, uint64_t n, uint64_t off) {
  char *p = buf;
  while (n) {
    ssize_t r = w ? pwrite(fd, p, n, (off_t)off) : pread(fd, p, n, (off_t)off);
    if (r <= 0) tl_fail(75, "frontier file %s failed: %s", w ? "write" : "read", r ? strerror(errno) : "unexpected end of file");
    p += r; n -= (uint64_t)r; off += (uint64_t)r;
  }
}

static int fp_file(void) {
  char p[4096];
  snprintf(p, sizeof p, "%s/tlac-fp-XXXXXX", fpdir);
  int fd = mkstemp(p);
  if (fd < 0) tl_fail(75, "cannot create a frontier file in %s: %s", fpdir, strerror(errno));
  unlink(p);
  return fd;
}

static void fp_ensure_fds(fplvl_t *L) {
  if (atomic_load_explicit(&L->sf, memory_order_acquire) >= 0) return;
  lock(&fp_fd_lk);
  if (atomic_load_explicit(&L->sf, memory_order_relaxed) < 0) {
    L->tf = fp_file();
    atomic_store_explicit(&L->sf, fp_file(), memory_order_release);
  }
  unlock(&fp_fd_lk);
}

static void fp_evict_level(uint32_t l) {
  fplvl_t *L = &flvls[l];
  if (!L->ram_cap) return;
  uint64_t rn = L->ram_n;
  if (rn) {
    fp_ensure_fds(L);
    if (NW) fp_io(1, L->sf, L->ram_st, rn * (uint64_t)NW * 4, 0);
    fp_io(1, L->tf, L->ram_par, rn * 8, 0);
    posix_fadvise(L->sf, 0, 0, POSIX_FADV_DONTNEED);
    posix_fadvise(L->tf, 0, 0, POSIX_FADV_DONTNEED);
    uint64_t bytes = rn * ((uint64_t)NW * 4 + 8);
    fp_ram_used = fp_ram_used > bytes ? fp_ram_used - bytes : 0;
  }
  if (L->ram_st) { munmap(L->ram_st, (size_t)(L->ram_cap * (uint64_t)NW * 4)); L->ram_st = NULL; }
  if (L->ram_par) { munmap(L->ram_par, (size_t)(L->ram_cap * 8)); L->ram_par = NULL; }
  L->ram_cap = 0;
  L->ram_n = 0;
}

static void fp_level_open(uint32_t l) {
  if (l >= lvcap) {
    uint32_t ocap = lvcap;
    lvcap = lvcap ? lvcap * 2 : 64;
    flvls = realloc(flvls, lvcap * sizeof(fplvl_t));
    if (!flvls) { perror("realloc"); exit(75); }
    memset(flvls + ocap, 0, (lvcap - ocap) * sizeof(fplvl_t));
  }
  while (fp_ram_lim && fp_ram_used > fp_ram_lim / 2 && fp_evict_ix < lvl) fp_evict_level(fp_evict_ix++);
  fplvl_t *L = &flvls[l];
  L->cnt = 0;
  L->ram_n = 0;
  L->ram_cap = 0;
  L->ram_st = NULL;
  L->ram_par = NULL;
  L->sf = -1;
  L->tf = -1;
  uint64_t eb = (uint64_t)NW * 4 + 8;
  uint64_t avail = fp_ram_lim > fp_ram_used ? fp_ram_lim - fp_ram_used : 0;
  uint64_t cap = avail / eb;
  if (cap > 0) {
    L->ram_cap = cap;
    if (NW) L->ram_st = reserve((size_t)(cap * (uint64_t)NW * 4));
    L->ram_par = reserve((size_t)(cap * 8));
  } else {
    L->sf = fp_file();
    L->tf = fp_file();
  }
}

static void fp_commit_batch(const uint32_t *w, const uint64_t *par, uint32_t nn) {
  if (!nn) return;
  uint64_t b = atomic_fetch_add_explicit(&nnext, nn, memory_order_relaxed);
  atomic_fetch_add_explicit(&nstates, nn, memory_order_relaxed);
  fplvl_t *L = &flvls[wl];
  if (b + nn <= L->ram_cap) {
    if (NW) memcpy(L->ram_st + b * (uint64_t)NW, w, (size_t)nn * (size_t)NW * 4);
    memcpy(L->ram_par + b, par, (size_t)nn * 8);
    return;
  }
  uint32_t inr = b < L->ram_cap ? (uint32_t)(L->ram_cap - b) : 0;
  if (inr) {
    if (NW) memcpy(L->ram_st + b * (uint64_t)NW, w, (size_t)inr * (size_t)NW * 4);
    memcpy(L->ram_par + b, par, (size_t)inr * 8);
  }
  uint32_t rem = nn - inr;
  uint64_t db = b + inr;
  fp_ensure_fds(L);
  if (NW) fp_io(1, L->sf, (void *)(w + (size_t)inr * NW), (uint64_t)rem * (uint64_t)NW * 4, db * (uint64_t)NW * 4);
  fp_io(1, L->tf, (void *)(par + inr), (uint64_t)rem * 8, db * 8);
}

static uint64_t fp_disk(void) {
  uint64_t n = 0;
  for (uint32_t l = 0; l < wl; l++) {
    if (flvls[l].cnt > flvls[l].ram_n) n += flvls[l].cnt - flvls[l].ram_n;
  }
  uint64_t cur = atomic_load(&nnext);
  if (cur > flvls[wl].ram_cap) n += cur - flvls[wl].ram_cap;
  return n * ((uint64_t)NW * 4 + 8);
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
  if (FP) {
    uint64_t x = atomic_load(&next_ix), hi = flvls[lvl].cnt;
    return hi - (x < hi ? x : hi) + atomic_load(&nnext);
  }
  uint64_t n = atomic_load(&nstates), x = atomic_load(&next_ix);
  uint64_t lo = x < lvl_hi ? x : lvl_hi;
  return n > lo ? n - lo : 0;
}

static void print_vars(int k, const V *b, int init) {
  printf("State %d:%s\n", k, init ? " <Initial predicate>" : "");
  for (int i = 0; i < NV; i++) {
    printf("/\\ %s = ", tl_spec.varnames[i]);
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

static int pack(const V *s, uint32_t *w) {
  if (tl_spec.pack) return tl_spec.pack(s, w);
  memcpy(w, s, (size_t)NW * 4);
  return 1;
}

static void print_packed(int k, const uint32_t *w, int init) {
  V s[NS];
  unpack(w, s);
  print_state(k, s, init);
}

static void fp_trace(uint32_t lvl, uint64_t pos, const V *extra) {
  uint32_t *buf = malloc((size_t)(lvl + 1) * (size_t)(NW ? NW : 1) * 4);
  if (!buf) { perror("malloc"); exit(75); }
  for (int64_t l = lvl; l >= 0; l--) {
    fplvl_t *L = &flvls[l];
    if (pos < L->ram_n) {
      if (NW) memcpy(buf + (uint64_t)l * NW, L->ram_st + pos * (uint64_t)NW, (size_t)NW * 4);
      if (l) pos = L->ram_par[pos];
    } else {
      if (NW) fp_io(0, L->sf, buf + (uint64_t)l * NW, (uint64_t)NW * 4, pos * (uint64_t)NW * 4);
      if (l) fp_io(0, L->tf, &pos, 8, pos * 8);
    }
  }
  for (uint32_t l = 0; l <= lvl; l++) print_packed((int)l + 1, buf + (uint64_t)l * NW, l == 0);
  if (extra) print_state((int)lvl + 2, extra, 0);
  free(buf);
}

static void print_trace(int64_t last, const V *extra) {
  if (FP) { fp_trace(lvl, (uint64_t)last, extra); return; }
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
  uint64_t ns = atomic_load(&nstates), vis = (RADIX || FP) ? (uint64_t)NPART * sizeof(part_t) : sizeof shards;
  if (RADIX) {
    for (uint32_t i = 0; i < NPART; i++) vis += part_bytes_for(parts[i].cap);
  } else if (FP) {
    for (uint32_t i = 0; i < NPART; i++) vis += parts[i].cap * 16;
  } else {
    for (uint32_t i = 0; i < NSHARD; i++) {
      vtab_t *t = atomic_load(&shards[i].vt); if (t) vis += vtab_bytes(t->cap);
    }
  }
  uint64_t fb = fp_ram_used + (uint64_t)NT * (uint64_t)FPCHUNK * NW * 4;
  double d = ns ? (double)ns : 1.0;
  struct { const char *name; uint64_t b; } r[] = {
    {"value payload", m.payload}, {"value headers", m.headers}, {"heap chunk slack", m.heap - m.payload - m.headers - m.tails}, {"slab chunk tails", m.tails},
    {"value offsets", m.off}, {"intern index", m.index}, {"retired intern tables", m.retired}, {FP ? "fingerprint table" : "visited index", vis},
    {FP ? "frontier buffers" : "states", FP ? fb : ns * (uint64_t)NW * 4}, {FP ? NULL : "parents", ns * 4}, {"arenas last expansion", m.ta_cur},
    {"arena peaks summed", m.ta_sum}, {"RSS", m.rss},
  };
  printf("Memory (MB, bytes per state):");
  for (size_t i = 0; i < sizeof r / sizeof r[0]; i++) if (r[i].name) printf("%s %s %llu %.1f", i ? "," : "", r[i].name, (unsigned long long)(r[i].b >> 20), (double)r[i].b / d);
  printf(", largest arena %llu MB\n", (unsigned long long)(m.ta_max >> 20));
  static const char *kn[] = {"bool", "int", "string", "set", "fcn", "lazy", "model value"};
  uint64_t tv = 0;
  printf("Interned values (count, per state):");
  for (int k = 0; k < 7; k++) { printf(" %s %llu %.3f,", kn[k], (unsigned long long)m.vals[k], (double)m.vals[k] / d); tv += m.vals[k]; }
  printf(" all %llu %.3f, records in slabs %llu, record shapes %llu\n", (unsigned long long)tv, (double)tv / d, (unsigned long long)m.slab, (unsigned long long)m.shapes);
}

static void stats_line(void) {
  printf("%llu states generated, %llu distinct states found, %llu states left on queue.\n",
         (unsigned long long)total_gen(), (unsigned long long)atomic_load(&nstates), (unsigned long long)queued());
  if (getenv("TLAC_MEMSTATS")) mem_stats();
}

static void max_eval(const V *s, uint64_t key, int64_t ref, const uint32_t *w) {
  int64_t r[NMAX];
  tl_spec.maxv((V *)s, r);
  for (int k = 0; k < NMAX; k++) {
    uint64_t p = ((uint64_t)((uint32_t)r[k] ^ 0x80000000u) << 32) | (uint32_t)~key;
    if (p <= atomic_load_explicit(&mx[k].best, memory_order_relaxed)) continue;
    lock(&mxlk);
    if (p > atomic_load_explicit(&mx[k].best, memory_order_relaxed)) {
      mx[k].ref = ref;
      mx[k].lev = lvl;
      if (FP) memcpy(mx[k].w, w, (size_t)NW * 4);
      atomic_store_explicit(&mx[k].best, p, memory_order_relaxed);
    }
    unlock(&mxlk);
  }
}

static void max_print(void) {
  if (mxdone) return;
  mxdone = 1;
  lock(&mxlk);
  for (int k = 0; k < NMAX; k++) {
    uint64_t b = atomic_load(&mx[k].best);
    if (!b) continue;
    printf("Maximum of %s: %d%s\n", tl_spec.maxnames[k], (int32_t)((uint32_t)(b >> 32) ^ 0x80000000u), bfsdone ? "" : " (lower bound)");
    if (!FP) print_trace(mx[k].ref, NULL);
    else if (mx[k].ref < 0) print_packed(1, mx[k].w, 1);
    else {
      V s[NS];
      unpack(mx[k].w, s);
      fp_trace(mx[k].lev, (uint64_t)mx[k].ref, s);
    }
  }
  unlock(&mxlk);
}

static _Noreturn void finish(int code) {
  if (NMAX) max_print();
  stats_line();
#ifdef TLAC_COUNT
  tl_cnt_report(atomic_load(&nstates));
#endif
  if (FP) {
    double n = (double)atomic_load(&nstates);
    printf("Fingerprint collision probability at most %.1e (n^2 / 2^129), key %016llx%016llx, %llu MB of frontier and trace files\n",
           n * n * 0x1p-129, (unsigned long long)fpk0, (unsigned long long)fpk1, (unsigned long long)(fp_disk() >> 20));
  }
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

static void fp_flush_out(tpool_t *tp) {
  uint32_t nn = tp->out_n;
  if (!nn) return;
  fp_commit_batch(tp->out_w, tp->out_par64, nn);
  if (tl_spec.ninv || NMAX) {
    uint64_t hx = head_ix;
    tl_transient_begin();
    for (uint32_t i = 0; i < nn; i++) {
      V s[2 * NS];
      unpack(tp->out_w + (size_t)i * NW, s);
      head_ix = tp->out_par64[i];
      uint64_t m = TL_MARK();
      int k = tl_spec.inv(s);
      if (k >= 0) violated_inv(k, (int64_t)tp->out_par64[i], s);
      if (NMAX) max_eval(s, lvl + 1, (int64_t)tp->out_par64[i], tp->out_w + (size_t)i * NW);
      TL_REL0(m);
    }
    head_ix = hx;
  }
  tp->out_n = 0;
}

static inline void fp_record_new(tpool_t *tp, const uint32_t *w, uint64_t par) {
  if (__builtin_expect(tp->out_n == tp->out_cap, 0)) fp_flush_out(tp);
  uint32_t idx = tp->out_n++;
  if (NW == 2) { tp->out_w[idx * 2] = w[0]; tp->out_w[idx * 2 + 1] = w[1]; }
  else if (NW == 4) memcpy(tp->out_w + (size_t)idx * 4, w, 16);
  else if (NW == 1) tp->out_w[idx] = w[0];
  else if (NW) memcpy(tp->out_w + (size_t)idx * NW, w, (size_t)NW * 4);
  tp->out_par64[idx] = par;
}

static void fp_dedup_part(tpool_t *me, uint32_t p) {
  part_t *pt = &parts[p];
  if (!pt->cap) fppart_grow(pt);
  for (int t = 0; t < NT; t++) {
    for (rblk_t *b = tpools[t].head[p]; b; b = b->next) {
      uint32_t n = b->n;
      const uint32_t *d = b->data;
      for (uint32_t i = 0; i < n; i++) {
        if (i + 8 < n) {
          const uint32_t *pw = d + (size_t)(i + 8) * REW;
          uint64_t ph1 = (uint64_t)pw[NW + 4] | ((uint64_t)pw[NW + 5] << 32);
          __builtin_prefetch((k128_t *)pt->tab + (ph1 & (pt->cap - 1)));
        }
        const uint32_t *w = d + (size_t)i * REW;
        uint64_t h0 = (uint64_t)w[NW + 2] | ((uint64_t)w[NW + 3] << 32);
        uint64_t h1 = (uint64_t)w[NW + 4] | ((uint64_t)w[NW + 5] << 32);
        if (fppart_insert(pt, h0, h1)) {
          uint64_t par = (uint64_t)w[NW] | ((uint64_t)w[NW + 1] << 32);
          fp_record_new(me, w, par);
        }
      }
    }
  }
  fp_flush_out(me);
}

static void radix_flush_out(tpool_t *tp) {
  uint32_t nn = tp->out_n;
  if (!nn) return;
  uint64_t base = atomic_fetch_add_explicit(&nstates, nn, memory_order_relaxed);
  if (base + nn >= 0xFFFFFFFEu) tl_fail(75, "state table full");
  if (NW) memcpy(states + base * (uint64_t)NW, tp->out_w, (size_t)nn * (size_t)NW * 4);
  memcpy(parent + base, tp->out_par, (size_t)nn * 4);
  if (tl_spec.ninv || NMAX) {
    uint64_t hx = head_ix;
    tl_transient_begin();
    for (uint32_t i = 0; i < nn; i++) {
      V s[2 * NS];
      unpack(tp->out_w + (size_t)i * NW, s);
      head_ix = tp->out_par[i];
      uint64_t m = TL_MARK();
      int k = tl_spec.inv(s);
      if (k >= 0) violated_inv(k, (int64_t)tp->out_par[i], s);
      if (NMAX) max_eval(s, base + i, (int64_t)(base + i), NULL);
      TL_REL0(m);
    }
    head_ix = hx;
  }
  tp->out_n = 0;
}

static inline void radix_record_new(tpool_t *tp, const uint32_t *w, uint32_t par) {
  if (__builtin_expect(tp->out_n == tp->out_cap, 0)) radix_flush_out(tp);
  uint32_t idx = tp->out_n++;
  if (NW == 2) { tp->out_w[idx * 2] = w[0]; tp->out_w[idx * 2 + 1] = w[1]; }
  else if (NW == 4) { memcpy(tp->out_w + (size_t)idx * 4, w, 16); }
  else if (NW == 1) { tp->out_w[idx] = w[0]; }
  else if (NW) { memcpy(tp->out_w + (size_t)idx * NW, w, (size_t)NW * 4); }
  tp->out_par[idx] = par;
}

static void radix_dedup_part(tpool_t *me, uint32_t p) {
  part_t *pt = &parts[p];
  if (!pt->cap && NW > 0) part_grow(pt);
  for (int t = 0; t < NT; t++) {
    for (rblk_t *b = tpools[t].head[p]; b; b = b->next) {
      uint32_t n = b->n;
      const uint32_t *d = b->data;
      if (NW == 2) {
        for (uint32_t i = 0; i < n; i++) {
          if (i + 8 < n) {
            const uint32_t *pw = d + (size_t)(i + 8) * 3;
            uint64_t pk = (uint64_t)pw[0] | ((uint64_t)pw[1] << 32);
            __builtin_prefetch((uint64_t *)pt->tab + (mix64(pk) & (pt->cap - 1)));
          }
          const uint32_t *w = d + (size_t)i * 3;
          uint64_t k = (uint64_t)w[0] | ((uint64_t)w[1] << 32);
          if (__builtin_expect(!k, 0)) {
            if (!pt->has_zero) { pt->has_zero = 1; pt->cnt++; radix_record_new(me, w, w[2]); }
            continue;
          }
          if (__builtin_expect((pt->cnt + 1) * 4 > pt->cap * 3, 0)) part_grow(pt);
          uint64_t mask = pt->cap - 1, j = mix64(k) & mask;
          uint64_t *tab = (uint64_t *)pt->tab;
          for (;;) {
            uint64_t e = tab[j];
            if (!e) { tab[j] = k; pt->cnt++; radix_record_new(me, w, w[2]); break; }
            if (e == k) break;
            j = (j + 1) & mask;
          }
        }
      } else if (NW == 4) {
        for (uint32_t i = 0; i < n; i++) {
          if (i + 8 < n) {
            const uint32_t *pw = d + (size_t)(i + 8) * 5;
            uint64_t pa = (uint64_t)pw[0] | ((uint64_t)pw[1] << 32);
            uint64_t pb = (uint64_t)pw[2] | ((uint64_t)pw[3] << 32);
            __builtin_prefetch((k128_t *)pt->tab + (shash128(pa, pb) & (pt->cap - 1)));
          }
          const uint32_t *w = d + (size_t)i * 5;
          uint64_t a = (uint64_t)w[0] | ((uint64_t)w[1] << 32);
          uint64_t b0 = (uint64_t)w[2] | ((uint64_t)w[3] << 32);
          if (__builtin_expect(!(a | b0), 0)) {
            if (!pt->has_zero) { pt->has_zero = 1; pt->cnt++; radix_record_new(me, w, w[4]); }
            continue;
          }
          if (__builtin_expect((pt->cnt + 1) * 4 > pt->cap * 3, 0)) part_grow(pt);
          uint64_t mask = pt->cap - 1, j = shash128(a, b0) & mask;
          k128_t *tab = (k128_t *)pt->tab;
          for (;;) {
            k128_t e = tab[j];
            if (!(e.a | e.b)) { tab[j] = (k128_t){a, b0}; pt->cnt++; radix_record_new(me, w, w[4]); break; }
            if (e.a == a && e.b == b0) break;
            j = (j + 1) & mask;
          }
        }
      } else if (NW == 3) {
        for (uint32_t i = 0; i < n; i++) {
          if (i + 8 < n) {
            const uint32_t *pw = d + (size_t)(i + 8) * 4;
            uint64_t pa = (uint64_t)pw[0] | ((uint64_t)pw[1] << 32);
            __builtin_prefetch((k128_t *)pt->tab + (shash128(pa, (uint64_t)pw[2]) & (pt->cap - 1)));
          }
          const uint32_t *w = d + (size_t)i * 4;
          uint64_t a = (uint64_t)w[0] | ((uint64_t)w[1] << 32);
          uint64_t b0 = (uint64_t)w[2];
          if (__builtin_expect(!(a | b0), 0)) {
            if (!pt->has_zero) { pt->has_zero = 1; pt->cnt++; radix_record_new(me, w, w[3]); }
            continue;
          }
          if (__builtin_expect((pt->cnt + 1) * 4 > pt->cap * 3, 0)) part_grow(pt);
          uint64_t mask = pt->cap - 1, j = shash128(a, b0) & mask;
          k128_t *tab = (k128_t *)pt->tab;
          for (;;) {
            k128_t e = tab[j];
            if (!(e.a | e.b)) { tab[j] = (k128_t){a, b0}; pt->cnt++; radix_record_new(me, w, w[3]); break; }
            if (e.a == a && e.b == b0) break;
            j = (j + 1) & mask;
          }
        }
      } else {
        for (uint32_t i = 0; i < n; i++) {
          if (NW > 4 && i + 8 < n) {
            uint64_t pj = shash(d + (size_t)(i + 8) * REW) & (pt->cap - 1);
            __builtin_prefetch(pt->fp + pj);
            __builtin_prefetch((uint32_t *)pt->tab + pj * (uint64_t)NW);
          }
          const uint32_t *w = d + (size_t)i * REW;
          if (part_insert_one(pt, w, shash(w))) radix_record_new(me, w, w[NW]);
        }
      }
    }
  }
  radix_flush_out(me);
}

static inline uint64_t calc_chunk(uint64_t n) {
  uint64_t c = n / ((uint64_t)NT * 4u);
  if (c < 1u) c = 1u;
  if (c > 256u) c = 256u;
  return c;
}

static void build_hslices(void) {
  uint32_t na = 0;
  for (uint32_t wi = 0; wi < PMWORDS; wi++) {
    uint64_t m = 0;
    for (int t = 0; t < NT; t++) m |= tpools[t].mask[wi];
    while (m) {
      uint32_t b = (uint32_t)__builtin_ctzll(m);
      act_parts[na++] = wi * 64u + b;
      m &= m - 1;
    }
  }
  uint32_t pos = 0;
  for (int t = 0; t < NT; t++) {
    uint32_t lo = pos;
    uint32_t lim = (uint32_t)(((uint64_t)(t + 1) * NPART) / (uint64_t)NT);
    while (pos < na && act_parts[pos] < lim) pos++;
    atomic_store_explicit(&hslices[t].cur, lo, memory_order_relaxed);
    hslices[t].hi = pos;
  }
}

static void tpool_reset(tpool_t *tp) {
  for (uint32_t wi = 0; wi < PMWORDS; wi++) {
    uint64_t m = tp->mask[wi];
    tp->mask[wi] = 0;
    while (m) {
      uint32_t b = (uint32_t)__builtin_ctzll(m);
      uint32_t p = wi * 64u + b;
      tp->head[p] = tp->tail[p] = NULL;
      m &= m - 1;
    }
  }
  size_t keep = 0;
  rslab_t *prev = NULL, *s = tp->slabs;
  while (s) {
    if (keep < scatter_thr_lim * 2) { keep += s->size; prev = s; s = s->next; }
    else {
      rslab_t *nx = s->next;
      munmap(s->base, s->size);
      free(s);
      if (prev) prev->next = nx;
      else tp->slabs = nx;
      s = nx;
    }
  }
  tp->cur_slab = tp->slabs;
  tp->slab_off = 0;
  tp->blk_bytes = 0;
}

static _Noreturn void outside(const V *s, int init) {
  V b[NV];
  tl_spec.boxall(s, b);
  int k = tl_spec.invb(b);
  if (k < 0) tl_fail(75, "a state outside the types derived from the invariants satisfies the invariants");
  tl_err_lock();
  atomic_fetch_add(&nstates, 1);
  if (init) {
    printf("Error: Invariant %s is violated by the initial state:\n", tl_spec.invnames[k]);
    print_vars(1, b, 1);
    finish(12);
  }
  printf("Error: Invariant %s is violated.\n", tl_spec.invnames[k]);
  print_trace((int64_t)head_ix, NULL);
  uint64_t len = 0;
  if (FP) len = lvl + 1;
  else for (int64_t i = (int64_t)head_ix; i >= 0; i = parent[i] == 0xFFFFFFFFu ? -1 : (int64_t)parent[i]) len++;
  print_vars((int)len + 1, b, 0);
  finish(12);
}

void tl_emit_init(V *s0) {
  tstat[tid].gen++;
  for (int i = 0; i < NS; i++) if (s0[i] == VNONE) tl_fail(75, "The initial state is not completely specified: %s", tl_spec.slotnames[i]);
  V tmp[NS];
  uint32_t w[NW];
  if (!pack(s0, w)) outside(s0, 1);
  if (tl_spec.nsym) { memcpy(tmp, s0, (size_t)NS * sizeof(V)); tl_spec.canon(tmp); pack(tmp, w); }
  int isnew;
  int64_t ix = -1;
  if (FP) {
    uint64_t h[2];
    fp_hash128(w, h);
    isnew = fppart_insert(&parts[(h[1] >> PSHIFT) & PMASK], h[0], h[1]);
    if (isnew) { uint64_t par = UINT64_MAX; fp_commit_batch(w, &par, 1); }
  } else if (RADIX) {
    uint64_t h = shash(w);
    isnew = part_insert_one(&parts[(h >> PSHIFT) & PMASK], w, h);
    if (isnew) {
      ix = (int64_t)atomic_fetch_add_explicit(&nstates, 1, memory_order_relaxed);
      if ((uint64_t)ix >= 0xFFFFFFFEu) tl_fail(75, "state table full");
      if (NW) memcpy(states + ix * (uint64_t)NW, w, (size_t)NW * 4);
      parent[ix] = 0xFFFFFFFFu;
    }
  } else ix = insert(w, 0xFFFFFFFFu, &isnew);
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
  if (NMAX) max_eval(s0, FP ? 0 : (uint64_t)ix, ix, w);
}

void tl_emit(V *s0, V *s1) {
  TL_ENTER(0);
  tstat[tid].gen++;
  cur_succ++;
  for (int i = 0; i < NS; i++) if (s1[i] == VNONE) tl_fail(75, "Successor state is not completely specified by the next-state action: %s", tl_spec.slotnames[i]);
  V psb[NS], tmp[NS];
  V *ps = s1;
  uint32_t w[NW];
  if (!ALL_TYPED) {
    ps = psb;
    const unsigned char *ty = tl_spec.typed;
    if (ty) for (int i = 0; i < NS; i++) { TL_SITE(tl_spec.nsites + i); ps[i] = ty[i] || s1[i] == VOOT ? s1[i] : tl_persist(s1[i]); }
    else for (int i = 0; i < NS; i++) { TL_SITE(tl_spec.nsites + i); ps[i] = tl_persist(s1[i]); }
    TL_SITE(0);
  }
  if (!tl_spec.nsym || tl_spec.pack) {
    if (!pack(ps, w)) outside(s1, 0);
  }
  if (tl_spec.nsym) {
    int sv = tl_transient;
    tl_transient = 0;
    memcpy(tmp, ps, (size_t)NS * sizeof(V));
    tl_spec.canon(tmp);
    tl_transient = sv;
    pack(tmp, w);
  }
  int isnew;
  int64_t idx = 0;
  if (RADIX) {
    radix_push(&tpools[tid], w, (uint32_t)head_ix);
    if (tl_spec.nact) {
      uint64_t m = TL_MARK();
      int k = tl_spec.act(s0, s1);
      if (k >= 0) {
        if (tl_spec.ninv) { int ik = tl_spec.inv(ps); if (ik >= 0) violated_inv(ik, (int64_t)head_ix, ps); }
        violated_act(k, (int64_t)head_ix, s1);
      }
      TL_REL0(m);
    }
    TL_LEAVE();
    return;
  }
  if (FP) {
    fp_radix_push(&tpools[tid], w, head_ix);
    if (tl_spec.nact) {
      uint64_t m = TL_MARK();
      int k = tl_spec.act(s0, s1);
      if (k >= 0) {
        if (tl_spec.ninv) { int ik = tl_spec.inv(ps); if (ik >= 0) violated_inv(ik, (int64_t)head_ix, ps); }
        violated_act(k, (int64_t)head_ix, s1);
      }
      TL_REL0(m);
    }
    TL_LEAVE();
    return;
  }
  idx = insert(w, (uint32_t)head_ix, &isnew);
  uint64_t m = TL_MARK();
  if (isnew && tl_spec.ninv) {
    int k = tl_spec.inv(ps);
    if (k >= 0) violated_inv(k, (int64_t)head_ix, ps);
  }
  if (isnew && NMAX) max_eval(ps, (uint64_t)idx, idx, w);
  if (tl_spec.nact) {
    int k = tl_spec.act(s0, s1);
    if (k >= 0) violated_act(k, (int64_t)head_ix, s1);
  }
  if (LIVE && (uint64_t)idx != head_ix) {
    elog_t *l = &elogs[tid];
    elog_need(l, (uint64_t)ES);
    uint32_t *e = l->p + l->n;
    e[0] = (uint32_t)idx;
    for (int w = 1; w < ES; w++) e[w] = 0;
    for (int f = 0; f < tl_spec.nfair; f++) {
      uint64_t m2 = TL_MARK();
      if (tl_spec.fstep[f](s0, s1)) e[1 + (f >> 5)] |= 1u << (f & 31);
      TL_REL0(m2);
    }
    l->n += (uint64_t)ES;
    l->p[cur_rec]++;
  }
  TL_REL0(m);
  TL_LEAVE();
}

static void live_bits(uint64_t i, V *s) {
  uint64_t *b = sbits + i * (uint64_t)SW;
  int nf = tl_spec.nfair;
  for (int f = 0; f < nf; f++) {
    uint64_t m = TL_MARK();
    if (tl_spec.fen[f](s)) b[f >> 6] |= 1ull << (f & 63);
    TL_REL0(m);
  }
  for (int l = 0; l < tl_spec.nlive; l++) {
    const tl_live *L = &tl_spec.lives[l];
    int k = nf + 3 * l;
    uint64_t m = TL_MARK();
    if (L->p(s)) b[k >> 6] |= 1ull << (k & 63);
    k++;
    if (L->q && L->q(s)) b[k >> 6] |= 1ull << (k & 63);
    k++;
    if (i < ninit && (!L->init || L->init(s))) b[k >> 6] |= 1ull << (k & 63);
    TL_REL0(m);
  }
}

static void expand(uint64_t i, const uint32_t *st) {
  V cur[2 * NS], s1[2 * NS];
  head_ix = i;
  tl_transient_begin();
  unpack(st, cur);
  tl_unassigned(s1, NS);
  cur_succ = 0;
  if (LIVE) {
    elog_t *l = &elogs[tid];
    elog_need(l, 1);
    cur_rec = l->n;
    l->p[l->n++] = 0;
    eix[i] = ((uint64_t)tid << 48) | cur_rec;
  }
  tl_spec.next(cur, s1);
  if (cur_succ == 0 && tl_spec.deadlock) {
    tl_err_lock();
    printf("Error: Deadlock reached.\n");
    print_trace((int64_t)i, NULL);
    finish(11);
  }
  if (LIVE) live_bits(i, cur);
}

static void *worker(void *arg) {
  tid = (int)(intptr_t)arg;
  tl_thread_init();
  in_search = 1;
  tpool_t *tp = RADIX ? &tpools[tid] : NULL;
  if (tp) {
    tp->out_cap = 4096;
    tp->out_w = malloc((size_t)tp->out_cap * (size_t)(NW ? NW : 1) * 4);
    tp->out_par = malloc((size_t)tp->out_cap * 4);
    if (!tp->out_w || !tp->out_par) { perror("malloc"); exit(75); }
  }
  for (;;) {
    uint64_t ch = lvl_chunk;
    for (;;) {
      if (RADIX && atomic_load_explicit(&scatter_full, memory_order_relaxed)) break;
      uint64_t c = atomic_fetch_add_explicit(&next_ix, ch, memory_order_relaxed);
      if (c >= lvl_hi) break;
      tl_qs();
      uint64_t e = c + ch < lvl_hi ? c + ch : lvl_hi;
      for (uint64_t i = c; i < e; i++) expand(i, states + i * NW);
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
    if (RADIX) {
      tl_offline();
      int r1 = pthread_barrier_wait(&bar);
      if (r1 == PTHREAD_BARRIER_SERIAL_THREAD) build_hslices();
      pthread_barrier_wait(&bar);
      tl_qs();
      for (int off = 0; off < NT; off++) {
        hslice_t *hs = &hslices[(tid + off) % NT];
        for (;;) {
          uint32_t k = atomic_fetch_add_explicit(&hs->cur, 1, memory_order_relaxed);
          if (k >= hs->hi) break;
          radix_dedup_part(tp, act_parts[k]);
        }
      }
      tl_offline();
      int r2 = pthread_barrier_wait(&bar);
      tpool_reset(tp);
      if (r2 == PTHREAD_BARRIER_SERIAL_THREAD) {
        atomic_store_explicit(&scatter_full, 0, memory_order_relaxed);
        if (atomic_load_explicit(&next_ix, memory_order_relaxed) >= lvl_hi) {
          lvl_lo = lvl_hi;
          lvl_hi = atomic_load(&nstates);
          lvl_chunk = calc_chunk(lvl_hi - lvl_lo);
          atomic_store(&next_ix, lvl_lo);
          done = lvl_lo == lvl_hi;
        }
      }
      pthread_barrier_wait(&bar);
      if (done) break;
    } else {
      tl_offline();
      int r = pthread_barrier_wait(&bar);
      if (r == PTHREAD_BARRIER_SERIAL_THREAD) {
        lvl_lo = lvl_hi;
        lvl_hi = atomic_load(&nstates);
        lvl_chunk = calc_chunk(lvl_hi - lvl_lo);
        atomic_store(&next_ix, lvl_lo);
        done = lvl_lo == lvl_hi;
      }
      pthread_barrier_wait(&bar);
      if (done) break;
    }
  }
  return NULL;
}

static void *fp_worker(void *arg) {
  tid = (int)(intptr_t)arg;
  tl_thread_init();
  in_search = 1;
  tpool_t *tp = &tpools[tid];
  tp->out_cap = 4096;
  tp->out_w = malloc((size_t)tp->out_cap * (size_t)(NW ? NW : 1) * 4);
  tp->out_par64 = malloc((size_t)tp->out_cap * 8);
  rbuf = malloc((size_t)FPCHUNK * (size_t)(NW ? NW : 1) * 4);
  if (!tp->out_w || !tp->out_par64 || !rbuf) { perror("malloc"); exit(75); }
  for (;;) {
    fplvl_t *L = &flvls[lvl];
    uint64_t hi = L->cnt, rn = L->ram_n, ch = lvl_chunk;
    for (;;) {
      if (atomic_load_explicit(&scatter_full, memory_order_relaxed)) break;
      uint64_t c = atomic_fetch_add_explicit(&next_ix, ch, memory_order_relaxed);
      if (c >= hi) break;
      tl_qs();
      uint64_t e = c + ch < hi ? c + ch : hi;
      if (e <= rn) {
        for (uint64_t i = c; i < e; i++) expand(i, L->ram_st + i * (uint64_t)NW);
      } else if (c >= rn) {
        if (NW) fp_io(0, L->sf, rbuf, (e - c) * (uint64_t)NW * 4, c * (uint64_t)NW * 4);
        for (uint64_t i = c; i < e; i++) expand(i, rbuf + (i - c) * NW);
      } else {
        for (uint64_t i = c; i < rn; i++) expand(i, L->ram_st + i * (uint64_t)NW);
        if (NW) fp_io(0, L->sf, rbuf, (e - rn) * (uint64_t)NW * 4, rn * (uint64_t)NW * 4);
        for (uint64_t i = rn; i < e; i++) expand(i, rbuf + (i - rn) * NW);
      }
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
    int r1 = pthread_barrier_wait(&bar);
    if (r1 == PTHREAD_BARRIER_SERIAL_THREAD) build_hslices();
    pthread_barrier_wait(&bar);
    tl_qs();
    for (int off = 0; off < NT; off++) {
      hslice_t *hs = &hslices[(tid + off) % NT];
      for (;;) {
        uint32_t k = atomic_fetch_add_explicit(&hs->cur, 1, memory_order_relaxed);
        if (k >= hs->hi) break;
        fp_dedup_part(tp, act_parts[k]);
      }
    }
    tl_offline();
    int r2 = pthread_barrier_wait(&bar);
    tpool_reset(tp);
    if (r2 == PTHREAD_BARRIER_SERIAL_THREAD) {
      atomic_store_explicit(&scatter_full, 0, memory_order_relaxed);
      if (atomic_load_explicit(&next_ix, memory_order_relaxed) >= hi) {
        fplvl_t *W = &flvls[wl];
        W->cnt = atomic_load(&nnext);
        W->ram_n = W->cnt < W->ram_cap ? W->cnt : W->ram_cap;
        fp_ram_used += W->ram_n * ((uint64_t)NW * 4 + 8);
        if (L->sf >= 0) {
          posix_fadvise(L->sf, 0, 0, POSIX_FADV_DONTNEED);
          posix_fadvise(L->tf, 0, 0, POSIX_FADV_DONTNEED);
        }
        lvl = wl;
        done = W->cnt == 0;
        lvl_chunk = calc_chunk(W->cnt);
        if (!done) {
          fp_level_open(++wl);
          atomic_store(&nnext, 0);
        }
        atomic_store(&next_ix, 0);
      }
    }
    pthread_barrier_wait(&bar);
    if (done) break;
  }
  return NULL;
}

static void fp_setup(void) {
  if (tl_spec.nlive) {
    printf("Error: refused: temporal properties need the full state graph, which TLAC_FP=1 does not keep\n");
    fflush(stdout);
    _exit(4);
  }
  const char *k = getenv("TLAC_FP_KEY");
  if (k) {
    if (strlen(k) != 32 || strspn(k, "0123456789abcdefABCDEF") != 32) tl_fail(75, "TLAC_FP_KEY must be 32 hexadecimal digits");
    char a[17] = {0};
    memcpy(a, k, 16);
    fpk0 = strtoull(a, NULL, 16);
    fpk1 = strtoull(k + 16, NULL, 16);
  } else {
    uint64_t r[2];
    FILE *f = fopen("/dev/urandom", "rb");
    if (!f || fread(r, sizeof r, 1, f) != 1) tl_fail(75, "cannot read /dev/urandom for the fingerprint key");
    fclose(f);
    fpk0 = r[0];
    fpk1 = r[1];
  }
  fp_hash_init();
  fpdir = getenv("TLAC_FP_DIR");
  if (!fpdir || !*fpdir) fpdir = getenv("TMPDIR");
  if (!fpdir || !*fpdir) fpdir = "/tmp";
  const char *rm = getenv("TLAC_FP_RAM_MB");
  uint64_t mb = rm ? strtoull(rm, NULL, 10) : 2048ull;
  fp_ram_lim = mb << 20;
  fp_level_open(0);
#ifdef HAVE_X86_AES
  const char *hname = fp_use_aes ? "AES-128" : "SipHash-2-4-128";
#else
  const char *hname = "SipHash-2-4-128";
#endif
  printf("Fingerprints: %s, key %016llx%016llx, frontier %s (%llu MB RAM budget)\n",
         hname, (unsigned long long)fpk0, (unsigned long long)fpk1, fpdir, (unsigned long long)mb);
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
  uint32_t *cyc = malloc(((uint64_t)k + 1) * 4 * (uint64_t)(nf + 3));
  uint64_t nc = 0;
  cyc[nc++] = e;
  uint32_t seen[8] = {0};
  uint32_t cur = e;
  for (int f = 0; f <= nf; f++) {
    int need_node = -1;
    if (f == nf) { if (kind == 2) need_node = kb; else break; }
    else if (tl_spec.fstrong[f]) { if (!en_any[f]) continue; }
    else if (nen_any[f]) need_node = f;
    if (need_node >= 0) {
      int done_ = 0;
      for (uint64_t i = 0; i < nc && !done_; i++) done_ = !sbit(cyc[i], need_node);
      if (done_) continue;
      uint32_t t = NONE;
      for (uint32_t i = 0; i < k && t == NONE; i++) if (!sbit(scc[i], need_node)) t = scc[i];
      uint64_t before = nc;
      path_to(cur, t, tg, cyc + nc, &nc);
      for (uint64_t i = before; i < nc; i++) step_labels(cyc[i - 1], cyc[i], seen);
      cur = t;
      continue;
    }
    if (seen[f >> 5] >> (f & 31) & 1u) continue;
    uint32_t ua = NONE, ub = NONE;
    for (uint32_t i = 0; i < k && ua == NONE; i++) {
      const uint32_t *rec = adj(scc[i]);
      for (uint32_t x = 0; x < rec[0]; x++) {
        const uint32_t *ed = rec + 1 + (uint64_t)x * ES;
        if (tag[ed[0]] == tg && (ed[1 + (f >> 5)] >> (f & 31) & 1u)) { ua = scc[i]; ub = ed[0]; break; }
      }
    }
    uint64_t before = nc;
    path_to(cur, ua, tg, cyc + nc, &nc);
    cyc[nc++] = ub;
    for (uint64_t i = before; i < nc; i++) step_labels(cyc[i - 1], cyc[i], seen);
    cur = ub;
  }
  path_to(cur, e, tg, cyc + nc, &nc);
  tl_err_lock();
  printf("Error: Temporal properties were violated.\n\nError: The following behavior constitutes a counter-example:\n\n");
  int n = 1;
  for (uint64_t i = 0; i < np; i++, n++) print_packed(n, states + (uint64_t)pre[i] * NW, n == 1);
  for (uint64_t i = 1; i + 1 < nc; i++, n++) print_packed(n, states + (uint64_t)cyc[i] * NW, 0);
  if (nc == 1) printf("State %d: Stuttering\n\n", n);
  else printf("Back to state %llu\n\n", (unsigned long long)np);
  finish(13);
}

static void live_check(void) {
  uint64_t N = atomic_load(&nstates);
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
  uint8_t *reach = malloc(N + 1);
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
      for (uint64_t v = 0; v < ninit; v++) if (sbit(v, kb + 2)) { reach[v] = 1; pa_own[v] = NONE; q[t++] = (uint32_t)v; }
      while (h < t) {
        uint32_t v = q[h++];
        const uint32_t *rec = adj(v);
        for (uint32_t e = 0; e < rec[0]; e++) {
          uint32_t w = rec[1 + (uint64_t)e * ES];
          if (!reach[w]) { reach[w] = 1; pa_own[w] = v; q[t++] = w; }
        }
      }
      pa = pa_own;
    } else memset(reach, 1, N);
#define INR(v) (kind == 0 || kind == 4 ? !sbit(v, kb) : kind == 1 ? !sbit(v, kb + 1) : 1)
#define INS(v) (kind == 0 || kind == 2 ? sbit(v, kb + 2) && INR(v) : reach[v] && (kind == 1 ? sbit(v, kb) && !sbit(v, kb + 1) : !sbit(v, kb)))
    memset(tag, 0, B);
    uint64_t qh = 0, qt = 0;
    for (uint64_t v = 0; v < N; v++) if (INS(v)) { tag[v] = 1; pb[v] = NONE; q[qt++] = (uint32_t)v; }
    while (qh < qt) {
      uint32_t v = q[qh++];
      const uint32_t *rec = adj(v);
      for (uint32_t e = 0; e < rec[0]; e++) {
        uint32_t w = rec[1 + (uint64_t)e * ES];
        if (!tag[w] && INR(w)) { tag[w] = 1; pb[w] = v; q[qt++] = w; }
      }
    }
    memcpy(work, q, qt * 4);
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
        if (ok) lasso(kind, kb, K, kn, tn, q, qt, pb, pa, en_any, nen_any);
      }
    }
#undef INR
#undef INS
  }
}

int main(void) {
  clock_gettime(CLOCK_MONOTONIC, &t0);
  setvbuf(stdout, NULL, _IOFBF, 1 << 16);
  const char *e = getenv("TLAC_THREADS");
  NT = e && atoi(e) > 0 ? atoi(e) : (int)sysconf(_SC_NPROCESSORS_ONLN);
  if (NT < 1) NT = 1;
  tstat = calloc((size_t)NT, sizeof(tstat_t));
  tl_rt_init();
  const char *fe = getenv("TLAC_FP");
  FP = fe && *fe && strcmp(fe, "0");
  if (FP) fp_setup();
  else {
    states = reserve((size_t)1 << 39);
    parent = reserve((size_t)1 << 34);
  }
  tl_error_hook = on_error;
  RADIX = !LIVE && !FP && !(NT == 1 && tl_spec.nact);
  if (RADIX || FP) {
    uint32_t np = 512u;
    while (np < (uint32_t)NT * 16u && np < 4096u) np *= 2u;
    NPART = np;
    PMASK = np - 1u;
    PMWORDS = np >> 6;
    PSHIFT = 64u - (uint32_t)__builtin_ctz(np);
    parts = calloc(NPART, sizeof(part_t));
    act_parts = malloc(NPART * sizeof(uint32_t));
    hslices = calloc((size_t)NT, sizeof(hslice_t));
    REW = (uint32_t)NW + (FP ? 6u : 1u);
    RBLK_BYTES = 2048u;
    while ((RBLK_BYTES - sizeof(rblk_t)) / 4u < (uint64_t)REW * 4u) RBLK_BYTES *= 2u;
    RBLK_CAP = (uint32_t)((RBLK_BYTES - sizeof(rblk_t)) / (4u * REW));
    const char *sm = getenv("TLAC_SCATTER_MB");
    uint64_t smb = sm ? strtoull(sm, NULL, 10) : 256ull;
    scatter_thr_lim = (size_t)((smb << 20) / (uint64_t)NT);
    if (scatter_thr_lim < (256u << 10)) scatter_thr_lim = 256u << 10;
    tpools = calloc((size_t)NT, sizeof(tpool_t));
    if (!parts || !act_parts || !hslices || !tpools) { perror("calloc"); exit(75); }
    for (int t = 0; t < NT; t++) {
      tpools[t].head = calloc(NPART, sizeof(rblk_t *));
      tpools[t].tail = calloc(NPART, sizeof(rblk_t *));
      tpools[t].mask = calloc(PMWORDS, sizeof(uint64_t));
      if (!tpools[t].head || !tpools[t].tail || !tpools[t].mask) { perror("calloc"); exit(75); }
    }
  }
  if (LIVE) {
    SW = (tl_spec.nfair + 3 * tl_spec.nlive + 63) / 64;
    ES = 1 + (tl_spec.nfair + 31) / 32;
    sbits = reserve((size_t)SW << 35);
    eix = reserve((size_t)1 << 35);
    elogs = calloc((size_t)NT, sizeof(elog_t));
  }
  NMAX = tl_spec.nmax;
  if (NMAX) {
    mx = calloc((size_t)NMAX, sizeof(max_t));
    if (!mx) { perror("calloc"); exit(75); }
    for (int k = 0; k < NMAX; k++) if (FP && !(mx[k].w = malloc((size_t)NW * 4))) { perror("malloc"); exit(75); }
  }
  tl_spec.consts();
  V s0[2 * NS];
  tl_unassigned(s0, NS);
  tl_spec.init(s0);
  ninit = atomic_load(&nstates);
  printf("Finished computing initial states: %llu distinct states generated.\n", (unsigned long long)atomic_load(&nstates));
  lvl_lo = 0;
  lvl_hi = atomic_load(&nstates);
  lvl_chunk = calc_chunk(lvl_hi - lvl_lo);
  atomic_store(&next_ix, 0);
  if (FP) {
    fplvl_t *L0 = &flvls[0];
    L0->cnt = atomic_load(&nnext);
    L0->ram_n = L0->cnt < L0->ram_cap ? L0->cnt : L0->ram_cap;
    fp_ram_used += L0->ram_n * ((uint64_t)NW * 4 + 8);
    lvl_chunk = calc_chunk(L0->cnt);
    atomic_store(&nnext, 0);
    fp_level_open(wl = 1);
  }
  if (tl_spec.typed) {
    ALL_TYPED = 1;
    for (int i = 0; i < NS; i++) if (!tl_spec.typed[i]) { ALL_TYPED = 0; break; }
  }
  pthread_barrier_init(&bar, NULL, (unsigned)NT);
  if (FP || NMAX || getenv("TLAC_MEMSTATS")) signal(SIGTERM, on_term);
  pthread_t *th = calloc((size_t)NT, sizeof(pthread_t));
  void *(*w)(void *) = FP ? fp_worker : worker;
  for (int i = 1; i < NT; i++) pthread_create(&th[i], NULL, w, (void *)(intptr_t)i);
  w((void *)(intptr_t)0);
  for (int i = 1; i < NT; i++) pthread_join(th[i], NULL);
  tl_qs();
  in_search = 0;
  bfsdone = 1;
  if (NMAX) max_print();
  if (LIVE) live_check();
  printf("Model checking completed. No error has been found.\n");
  finish(0);
}
