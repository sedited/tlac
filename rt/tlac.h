#ifndef TLAC_H
#define TLAC_H
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>

typedef uint32_t V;
#define VNONE 0xFFFFFFFFu
#define VOOT 0xFFFFFFFEu
#define VFALSE 0u
#define VTRUE 1u

enum { K_BOOL, K_INT, K_STR, K_SET, K_FCN, K_LAZY, K_MV };
enum { L_SEQ, L_FCNS, L_RCDS, L_SUBSET, L_NAT, L_INT, L_PROD, L_CUP, L_INTV, L_STRING, L_DIFF, L_CAP, L_ENUM, L_ANY };
#define F_SEQ 0x100u
#define F_REC 0x200u
#define F_FCN 0x1000u
#define F_LAZY 0x400u
#define F_HAS_LAZY 0x800u
#define LZF_HDR 6u
enum { L_THUNK = L_ANY + 1 };

extern uint32_t *tl_heap;
extern uint64_t *tl_off;

#define VKSHIFT 28
#define VIDX 0x0FFFFFFFu
#define VT 0x80000000u
extern __thread uint32_t *tl_ta;
extern __thread int tl_transient;
extern __thread uint64_t tl_ta_top;
extern __thread uint64_t tl_ep_gen;
extern __thread const V *tl_ep_s0;
void tl_ep_reset(void);
V tl_ep_pin(V v);
void tl_release_slow(uint64_t m, V *const *roots, int n);
#define TL_MARK() tl_ta_top
#define TL_REL(m, n, ...) do { if (tl_ta_top != (m)) tl_release_slow((m), (V *[]){__VA_ARGS__}, (n)); } while (0)
#define TL_REL0(m) do { if (tl_ta_top != (m)) tl_release_slow((m), NULL, 0); } while (0)
enum { TLC_BOX, TLC_UNBOX, TLC_IHIT, TLC_INEW, TLC_TRANS, TLC_APPLY, TLC_RECGET, TLC_SETMK, TLC_SETMEM, TLC_SEQ, TLC_EXCEPT, TLC_FCNMK, TLC_MHIT, TLC_MMISS, TLC_NK };
#ifdef TLAC_COUNT
extern __thread uint64_t *tl_cnt;
extern __thread int tl_site;
void tl_cnt_report(uint64_t nstates);
#define TLC(k) (tl_cnt[(size_t)tl_site * TLC_NK + (k)]++)
#define TL_SITE(n) (tl_site = (n))
#define TL_ENTER(n) int _tps = tl_site; tl_site = (n)
#define TL_LEAVE() (tl_site = _tps)
#define TL_RET(e) ({ V _tr = (e); tl_site = _tps; _tr; })
#define TLBX(e) ({ TLC(TLC_BOX); (e); })
#elif defined(TLAC_FUZZ)
extern __thread uint32_t tl_actseq;
extern __thread int tl_fuzz_site;
extern __thread uint32_t tl_fuzz_act_site_seq;
extern __thread int tl_fuzz_act_site;
#define TLC(k) ((void)0)
#define TL_SITE(n) do { if (tl_actseq != tl_fuzz_act_site_seq) { tl_fuzz_act_site_seq = tl_actseq; tl_fuzz_act_site = tl_fuzz_site; } tl_fuzz_site = (n); } while (0)
#define TL_ENTER(n) int _tps = tl_fuzz_site; TL_SITE(n)
#define TL_LEAVE() (tl_fuzz_site = _tps)
#define TL_RET(e) ({ V _tr = (e); tl_fuzz_site = _tps; _tr; })
#define TLBX(e) (e)
#else
#define TLC(k) ((void)0)
#define TL_SITE(n) ((void)0)
#define TL_ENTER(n) ((void)0)
#define TL_LEAVE() ((void)0)
#define TL_RET(e) (e)
#define TLBX(e) (e)
#endif
#if defined(TLAC_STATS) || defined(TLAC_FUZZ) || defined(TLAC_DUMP_DOT) || defined(TLAC_WORK)
extern __thread int tl_act_id;
#define TL_ACT(id) (tl_act_id = (id))
#else
#define TL_ACT(id) ((void)0)
#endif
#define K_RS 7u
#define RSHIFT 12
#define RMASK ((1u << RSHIFT) - 1)
typedef struct { uint64_t off; V shape; uint32_t n; } tl_rchunk;
extern tl_rchunk tl_rch[];
static inline int VRS(V v) { return (v >> VKSHIFT) == K_RS; }
static inline const tl_rchunk *rchunk(V v) { return &tl_rch[(v & VIDX) >> RSHIFT]; }
static inline uint32_t *rs_vals(V v) { const tl_rchunk *c = rchunk(v); return tl_heap + c->off + (uint64_t)(v & RMASK) * c->n; }
static inline __attribute__((always_inline)) uint32_t *vp(V v) { return (v & VT) ? tl_ta + ((size_t)(v & VIDX) << 2) : tl_heap + tl_off[v]; }
static inline uint32_t VK(V v) { return VRS(v) ? K_FCN : (v >> VKSHIFT) & 7u; }
static inline uint32_t VSUB(V v) { return (vp(v)[0] >> 16) & 0xffu; }
static inline uint32_t VN(V v) { return VRS(v) ? rchunk(v)->n : vp(v)[1]; }
static inline uint32_t *VD(V v) { return vp(v) + 4; }
static inline int VSEQ(V v) { return !VRS(v) && (vp(v)[0] & F_SEQ) != 0; }
extern __thread int tl_keep_lazy;
extern __thread int tl_in_init;
extern __thread int tl_no_cache;
extern __thread int tl_any_lazy;
extern __thread int tl_pin_lazy;
extern __thread uint64_t tl_lazy_min;
typedef struct { V (*apply)(V f, V arg, int sel); V (*force)(V f); uint32_t ncaps; uint32_t pure; } tl_lzf_desc;
typedef V (*tl_lzt_fn)(V t);
static inline int VLAZYF(V v) { return __builtin_expect((v & VT) != 0, 0) && __builtin_expect(tl_any_lazy, 0) && ((v >> VKSHIFT) & 7u) == K_FCN && (tl_ta[(size_t)(v & VIDX) << 2] & F_LAZY) != 0; }
static inline int VLAZYT(V v) { return __builtin_expect((v & VT) != 0, 0) && __builtin_expect(tl_any_lazy, 0) && ((v >> VKSHIFT) & 7u) == K_LAZY && ((tl_ta[(size_t)(v & VIDX) << 2] >> 16) & 0xffu) == L_THUNK; }
static inline int VHASLAZY(V v) { return __builtin_expect((v & VT) != 0, 0) && __builtin_expect(tl_any_lazy, 0) && v < VOOT && (tl_ta[(size_t)(v & VIDX) << 2] & F_HAS_LAZY) != 0; }
static inline V *lzf_s0(V v) { uint32_t *e = vp(v); return (V *)(uintptr_t)((uint64_t)e[6] | ((uint64_t)e[7] << 32)); }
static inline V *lzf_s1(V v) { uint32_t *e = vp(v); return (V *)(uintptr_t)((uint64_t)e[8] | ((uint64_t)e[9] << 32)); }
static inline V lzf_dom(V v) { return vp(v)[4 + LZF_HDR + 1]; }
static inline V *lzf_caps(V v) { return vp(v) + 4 + LZF_HDR + 2; }
static inline V *lzt_caps(V v) { return vp(v) + 4 + LZF_HDR + 1; }
V tl_ep_pin_lz(V v);
V mk_lzf(uint32_t desc_id, int init_kl, V *s0, V *s1, V dom, const V *caps, uint32_t ncaps);
V fcn_force(V f);
V mk_lzt(uint32_t fn_id, uint32_t flags, V *s0, V *s1, const V *caps, uint32_t ncaps);
V tl_lzt_force_slow(V t, int cache);
#define TL_FORCE_LAZY(v) do { if (__builtin_expect(VLAZYF(v), 0)) (v) = fcn_force(v); } while (0)
#ifdef TLAC_ASSERT_LAZY
#include <stdlib.h>
int tl_v_has_lazy_walk(V v);
#define TL_ASSERT_NOT_LAZY(v) do { V _av = (v); if ((_av & VT) != 0 && ((_av >> VKSHIFT) & 7u) == K_FCN && (tl_ta[(size_t)(_av & VIDX) << 2] & F_LAZY) != 0) { fprintf(stderr, "TLAC_ASSERT_LAZY: %s:%d\n", __FILE__, __LINE__); abort(); } } while (0)
#define TL_CHECK_HAS_LAZY(v) do { V _cv = (v); if (_cv < VOOT && VHASLAZY(_cv) != tl_v_has_lazy_walk(_cv)) { fprintf(stderr, "TLAC_ASSERT_LAZY: F_HAS_LAZY mismatch at %s:%d (flag=%d walk=%d)\n", __FILE__, __LINE__, VHASLAZY(_cv), tl_v_has_lazy_walk(_cv)); abort(); } } while (0)
#else
#define TL_ASSERT_NOT_LAZY(v) ((void)0)
#define TL_CHECK_HAS_LAZY(v) ((void)0)
#endif
static inline V tl_lzt_force(V t, int cache) {
  if (!__builtin_expect(VLAZYT(t), 0)) return t;
  uint32_t *e = tl_ta + ((size_t)(t & VIDX) << 2);
  if (!(e[5] & 1u) && e[4 + LZF_HDR] != VNONE && ((cache && !tl_no_cache) || !VHASLAZY(e[4 + LZF_HDR]))) {
    V r = e[4 + LZF_HDR];
    TL_CHECK_HAS_LAZY(r);
    return r;
  }
  return tl_lzt_force_slow(t, cache);
}

void tl_rt_init(void);
void tl_thread_init(void);
void tl_err_lock(void);
V tl_persist_slow(V v);
static inline V tl_persist(V v) {
  if (__builtin_expect(!(v & VT) || v == VNONE, 1)) return v;
  return tl_persist_slow(v);
}
void tl_transient_begin(void);
void tl_qs(void);
void tl_offline(void);
void tl_retire(void *p, uint64_t bytes);
typedef struct { uint64_t vals[8], slab, shapes, payload, headers, heap, tails, off, index, retired, ta_cur, ta_max, ta_sum, rss; } tl_mem;
void tl_mem_stats(tl_mem *m);
uint64_t tl_val_bytes(void);
#define TL_LOCAL 0x1000
_Noreturn void tl_fail(int code, const char *fmt, ...);
void tl_print(FILE *f, V v);
void tl_oprint(FILE *f, V v);
void tl_print_dot(FILE *f, V v);
void tl_vhash(V v, uint64_t *h0, uint64_t *h1);
void tl_vhash128(V v, uint64_t *h0, uint64_t *h1);

extern V VEMPTY_SET, VEMPTY_SEQ, VBOOL_SET;
#define VINT_HEAP 0x08000000u
#define VINT_MIN (-67108864ll)
#define VINT_MAX (67108863ll)
V v_int_slow(int64_t x);
int64_t int_of_slow(V v);
static inline V v_int(int64_t x) {
  if (__builtin_expect(x >= VINT_MIN && x <= VINT_MAX, 1))
    return (K_INT << VKSHIFT) | ((uint32_t)x & 0x07FFFFFFu);
  return v_int_slow(x);
}
static inline int64_t int_of(V v) {
  if (__builtin_expect((v >> 27) == (K_INT << 1), 1))
    return (int64_t)((int32_t)((v & 0x07FFFFFFu) << 5) >> 5);
  return int_of_slow(v);
}
static inline V v_bool(int b) { return b ? VTRUE : VFALSE; }
int truth_slow(V v);
static inline int truth(V v) {
  if (__builtin_expect(v <= VTRUE, 1)) return (int)v;
  return truth_slow(v);
}
V v_str(uint32_t rank, const char *name);
V v_mv(uint32_t rank, const char *name);
V tl_str_of(const char *s, size_t n);
V tl_permutations(V s);
void tl_sym_init(V perms);
void tl_sym_canon(V *s);
int tl_sym_nperms(void);
V tl_sym_perm_slow(int p, V v);
static inline V tl_sym_perm(int p, V v) {
  uint32_t kd = VK(v);
  if (kd == K_BOOL || kd == K_INT || kd == K_STR) return v;
  return tl_sym_perm_slow(p, v);
}

int vcmp(V a, V b);
V set_force_slow(V s);
static inline V set_force(V s) {
  if (__builtin_expect(VK(s) == K_SET, 1)) return s;
  return set_force_slow(s);
}
static inline V v_norm(V v) {
  if (__builtin_expect(VK(v) != K_LAZY, 1)) return v;
  return set_force_slow(v);
}
#ifdef TLAC_ANY
#define EL_NORM(v) (VSUB(v) == L_ANY ? (v) : v_norm(v))
#else
#define EL_NORM(v) v_norm(v)
#endif
V tl_norm_state_slow(V v);
static inline V tl_norm_state(V v) {
  if (__builtin_expect(VK(v) == K_LAZY, 0)) return tl_norm_state_slow(v);
  return v;
}
V tl_force_fin_lazy(V v);
V tl_force_fin_deep(V v);
V tl_lazy_dom_set(V v, uint32_t n);
V tl_lazy_dom_force(V v, uint32_t n);
int veq_safe(V a, V b);
int veq_slow(V a, V b);
int veq_fr(V a, V b);
extern int tl_mv_any_typed;
#if defined(TLAC_NOFAST) || defined(TLAC_ANY)
static inline int veq(V a, V b) { return a == VNONE || b == VNONE ? a == b : veq_slow(a, b); }
#else
int veq_self_slow(V a);
static inline int veq(V a, V b) {
  if (a == b) return __builtin_expect((a & VT) && tl_any_lazy, 0) ? veq_self_slow(a) : 1;
  uint32_t ka = VK(a);
  if (ka == VK(b)) {
    if (ka == K_STR || (ka == K_MV && !tl_mv_any_typed) || ka == K_BOOL || (ka == K_INT && !((a | b) & VINT_HEAP))) return 0;
    if (ka == K_SET && (a == VEMPTY_SET || b == VEMPTY_SET)) return VN(a) == VN(b);
  }
  return veq_slow(a, b);
}
#endif

size_t tmp_mark(void);
void tmp_release(size_t m);
V *tmp_alloc(size_t n);

V mk_set(V *e, size_t n);
V mk_set_sorted(V *e, size_t n);
V mk_fcn(V *k, V *v, size_t n);
V mk_rec_shape(const V *k, size_t n);
V mk_rec_v(V shape, V *v, size_t n);
V mk_rec_kv(V *k, V *v, size_t n);
V mk_seq(V *v, size_t n);
V mk_lazy(uint32_t sub, V *a, size_t n);
V v_interval(int64_t lo, int64_t hi);

int set_mem(V s, V x);
int set_mem_u(V s, V x);
int set_mem_n(V s, V x);
int set_mem_v(V s, V x);
int set_mem_cup(V a, V b, V x, int ua, int ub);
extern V tl_chr[128];
V set_union(V a, V b);
V set_add(V s, V x);
V set_add_rev(V x, V s);
V set_add_in(V s, V x);
V set_del(V s, V x);
V set_del_at(V s, uint32_t idx);
V set_first(V s);
V set_del_first(V s);
V set_inter(V a, V b);
V set_diff(V a, V b);
int set_subseteq(V a, V b);
int64_t set_card_lazy(V s);
static inline int64_t set_card(V s) { return VK(s) == K_SET ? (int64_t)VN(s) : set_card_lazy(s); }
V set_bigunion(V s);
V set_subset(V s);
V set_fcns(V d, V r);
V set_seqs(V s);
V set_prod(V *s, size_t n);
V set_rcds(V *k, V *s, size_t n);

V fcn_apply_slow(V f, V x);
static inline V fcn_apply(V f, V x) {
#ifdef TLAC_NOFAST
  return fcn_apply_slow(f, x);
#else
  if (__builtin_expect(!VRS(f) && ((f >> VKSHIFT) & 7u) == K_FCN && (x >> 27) == (K_INT << 1), 0)) {
    uint32_t *e = vp(f);
    if (e[0] & F_SEQ) {
      int32_t i = (int32_t)((x & 0x07FFFFFFu) << 5) >> 5;
      uint32_t n = e[1];
      if (__builtin_expect(i >= 1 && (uint32_t)i <= n, 1)) { TLC(TLC_APPLY); return e[4 + n + (uint32_t)(i - 1)]; }
    }
  }
  return fcn_apply_slow(f, x);
#endif
}
V fcn_apply_fr(V f, V x);
V fcn_apply_pos(V f, V x, uint32_t *pos);
V fcn_apply2(V f, V a, V b);
V fcn_domain(V f);
V fcn_select(V f, V *path, int plen);
V fcn_select1_pos(V f, V k, uint32_t *pos);
V fcn_update(V f, V *path, int plen, V nv);
V fcn_update_own(V f, V *path, int plen, V nv);
V fcn_update1_pos(V f, uint32_t pos, V nv);
V fcn_update1_own_pos(V f, uint32_t pos, V nv);
V rec_get(V r, V field);
V rec_get_slow(V r, V field, uint64_t *ic);
static inline V rec_get_c(V r, V field, uint64_t *ic) {
#ifdef TLAC_NOFAST
  (void)ic;
  return rec_get(r, field);
#endif
  TLC(TLC_RECGET);
  uint64_t c = *ic;
  if (VRS(r)) {
    const tl_rchunk *k = rchunk(r);
    if (k->shape == (uint32_t)(c >> 32)) return tl_heap[k->off + (uint64_t)(r & RMASK) * k->n + (uint32_t)c];
  } else if (VK(r) == K_FCN) {
    uint32_t *e = vp(r);
    if ((e[0] & F_REC) && e[4] == (uint32_t)(c >> 32)) return e[5 + (uint32_t)c];
  }
  return rec_get_slow(r, field, ic);
}

typedef struct { V *t; uint32_t cap, look, hit; int off, keep; } tl_mc;
V *tl_memo_slot(tl_mc *c, int n, const V *k);
static inline uint64_t tl_mhash1(V k0) {
  uint64_t h = (0x51ed27ull ^ k0) * 0x9e3779b97f4a7c15ull;
  return h ^ (h >> 33);
}
static inline uint64_t tl_mhash(int n, const V *k) {
  if (n == 1) return tl_mhash1(k[0]);
  uint64_t h = 0x51ed27ull;
  for (int i = 0; i < n; i++) {
    h ^= (uint64_t)k[i] + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
    h *= 0xff51afd7ed558ccdull;
    h ^= h >> 33;
  }
  return h;
}
static inline V tl_memo_get(tl_mc *c, int n, const V *k, V **slot) {
  V *e;
  if (__builtin_expect(c->off, 0)) { *slot = NULL; return VNONE; }
  if (__builtin_expect(c->t != NULL && c->look < 16383u, 1)) {
    if (n == 1) {
      V k0 = k[0];
      c->look++;
      if (__builtin_expect((k0 & VT) || k0 == VNONE, 0)) { *slot = NULL; return VNONE; }
      e = *slot = c->t + (size_t)(tl_mhash1(k0) & (c->cap - 1)) * 2;
      if (e[1] && e[0] == k0) { c->hit++; TLC(TLC_MHIT); return e[1] - 1; }
      return VNONE;
    }
    c->look++;
    for (int i = 0; i < n; i++) if ((k[i] & VT) || k[i] == VNONE) { *slot = NULL; return VNONE; }
    e = *slot = c->t + (size_t)(tl_mhash(n, k) & (c->cap - 1)) * (size_t)(n + 1);
  } else {
    e = *slot = tl_memo_slot(c, n, k);
    if (!e) return VNONE;
  }
  if (!e[n]) return VNONE;
  for (int i = 0; i < n; i++) if (e[i] != k[i]) return VNONE;
  c->hit++;
  TLC(TLC_MHIT);
  return e[n] - 1;
}
V tl_memo_getp_lazy(tl_mc *c, int n, int np, V *k, V **slot);
V tl_memo_put_lazy(tl_mc *c, V *e, int n, const V *k, V r);
static inline __attribute__((always_inline)) V tl_memo_getp(tl_mc *c, int n, int np, V *k, V **slot) {
  if (__builtin_expect(c->off, 0)) { *slot = NULL; return VNONE; }
  if (__builtin_expect(tl_keep_lazy | tl_any_lazy, 0)) return tl_memo_getp_lazy(c, n, np, k, slot);
  if (!c->off && !c->keep) for (int i = 0; i < np; i++) if ((k[i] & VT) && k[i] != VNONE) k[i] = tl_persist(k[i]);
  return tl_memo_get(c, n, k, slot);
}
static inline V tl_memo_put(tl_mc *c, V *e, int n, const V *k, V r) {
  if (!e) return r;
  if (__builtin_expect(tl_keep_lazy | tl_any_lazy, 0)) return tl_memo_put_lazy(c, e, n, k, r);
  TLC(TLC_MMISS);
  r = tl_persist(r);
  e = c->t + (size_t)(tl_mhash(n, k) & (c->cap - 1)) * (size_t)(n + 1);
  for (int i = 0; i < n; i++) e[i] = k[i];
  e[n] = r + 1;
  return r;
}

int64_t seq_len_slow(V s);
V tl_str_tup(V s);
V seq_head_slow(V s);
static inline int64_t seq_len(V s) {
#ifdef TLAC_NOFAST
  return seq_len_slow(s);
#endif
  TLC(TLC_SEQ);
  if (__builtin_expect(VK(s) == K_FCN && !VLAZYF(s) && (VSEQ(s) || VN(s) == 0), 1)) return (int64_t)VN(s);
  return seq_len_slow(s);
}
static inline V seq_head(V s) {
#ifdef TLAC_NOFAST
  return seq_head_slow(s);
#endif
  TLC(TLC_SEQ);
  if (__builtin_expect(VK(s) == K_FCN && VSEQ(s) && VN(s) > 0, 1)) return VD(s)[VN(s)];
  return seq_head_slow(s);
}
V seq_tail(V s);
V seq_append(V s, V x);
V seq_tail_append(V s, V x);
V seq_concat(V a, V b);
V seq_subseq(V s, int64_t m, int64_t n);

enum { PH_NONE, PH_CONST, PH_INIT, PH_NEXT, PH_INV, PH_ACT, PH_LIVE, PH_LIVEINIT, PH_ACONS, PH_INCOMP, PH_CONS, PH_VIEW, PH_INITPROP, PH_MAX, PH_WORK };
extern __thread int tl_phase, tl_aid;

static inline int64_t i_chk(int64_t x) {
#ifdef TLAC_WORK
  if (__builtin_expect(tl_phase == PH_WORK, 0)) return x;
#endif
  if (__builtin_expect(x > 2147483647ll || x < -2147483648ll, 0)) tl_fail(255, "overflow");
  return x;
}
static inline int64_t i_add(int64_t a, int64_t b) {
#ifdef TLAC_WORK
  if (__builtin_expect(tl_phase == PH_WORK, 0)) {
    int64_t r;
    if (__builtin_add_overflow(a, b, &r)) tl_fail(75 | TL_LOCAL, "work integer overflow");
    return r;
  }
#endif
  return i_chk(a + b);
}
static inline int64_t i_sub(int64_t a, int64_t b) {
#ifdef TLAC_WORK
  if (__builtin_expect(tl_phase == PH_WORK, 0)) {
    int64_t r;
    if (__builtin_sub_overflow(a, b, &r)) tl_fail(75 | TL_LOCAL, "work integer overflow");
    return r;
  }
#endif
  return i_chk(a - b);
}
static inline int64_t i_mul(int64_t a, int64_t b) {
#ifdef TLAC_WORK
  if (__builtin_expect(tl_phase == PH_WORK, 0)) {
    int64_t r;
    if (__builtin_mul_overflow(a, b, &r)) tl_fail(75 | TL_LOCAL, "work integer overflow");
    return r;
  }
#endif
  return i_chk(a * b);
}
static inline int64_t i_neg(int64_t a) {
#ifdef TLAC_WORK
  if (__builtin_expect(tl_phase == PH_WORK, 0)) {
    if (a == INT64_MIN) tl_fail(75 | TL_LOCAL, "work integer overflow");
    return -a;
  }
#endif
  return i_chk(-a);
}
static inline int64_t i_div(int64_t x, int64_t y) {
  if (y == 0) tl_fail(255, "div by 0");
#ifdef TLAC_WORK
  if (__builtin_expect(tl_phase == PH_WORK, 0)) {
    if (x == INT64_MIN && y == -1) tl_fail(75 | TL_LOCAL, "work integer overflow");
    int64_t q = x / y;
    if ((x % y != 0) && ((x < 0) != (y < 0))) q--;
    return q;
  }
#endif
  int64_t q = x / y;
  if ((x % y != 0) && ((x < 0) != (y < 0))) q--;
  return i_chk(q);
}
static inline int64_t i_mod(int64_t x, int64_t y) {
  if (y <= 0) tl_fail(255, "mod");
  int64_t r = x % y;
  if (r < 0) r += y;
  return r;
}
static inline int64_t i_pow(int64_t x, int64_t y) {
  int64_t r = 1;
  if (y < 0 || (y == 0 && x == 0)) tl_fail(255, "pow");
#ifdef TLAC_WORK
  if (__builtin_expect(tl_phase == PH_WORK, 0)) {
    for (int64_t i = 0; i < y; i++) if (__builtin_mul_overflow(r, x, &r)) tl_fail(75 | TL_LOCAL, "work integer overflow");
    return r;
  }
#endif
  for (int64_t i = 0; i < y; i++) { r *= x; if (r > 2147483647ll || r < -2147483648ll) tl_fail(255, "overflow"); }
  return r;
}
typedef struct tl_th { V (*f)(struct tl_th *); V *s0, *s1; V memo; V *c; void **p; uint32_t flags; } tl_th;
V tl_lzt_th_call(tl_th *t);
#define tl_val(v) (&(tl_th){NULL, NULL, NULL, (v), NULL, NULL, 0u})
static inline tl_th *tl_lzt_th_init(tl_th *t, V *slot) {
  V v = *slot;
  if (!VLAZYT(v)) { *t = (tl_th){NULL, NULL, NULL, v, NULL, NULL, 0u}; return t; }
  uint32_t *e = tl_ta + ((size_t)(v & VIDX) << 2);
  if (!(e[5] & 1u) && e[4 + LZF_HDR] != VNONE && !VHASLAZY(e[4 + LZF_HDR])) {
    *t = (tl_th){NULL, NULL, NULL, e[4 + LZF_HDR], NULL, NULL, 0u}; return t;
  }
  *t = (tl_th){tl_lzt_th_call, NULL, NULL, VNONE, slot, NULL, 0u};
  return t;
}
#define tl_lzt_th(v) tl_lzt_th_init(&(tl_th){0}, &(V){(v)})
#define TL_THF(n, fl, f, ...) V n##c[] = {__VA_ARGS__}; tl_th n##s = {f, s0, s1, VNONE, n##c, NULL, (fl)}; tl_th *n = &n##s;
#define TL_THPF(n, fl, f, ...) V n##c[] = {__VA_ARGS__}; tl_th n##s = {f, s0, s1, VNONE, n##c, n##p, (fl)}; tl_th *n = &n##s;
static inline V tl_force_c(tl_th *t, int cache) {
  if (__builtin_expect(t->f == tl_lzt_th_call, 0)) return tl_lzt_force(t->c[0], cache);
  if (t->memo != VNONE && (!t->f || __builtin_expect(cache, 1) || !VHASLAZY(t->memo))) return t->memo;
  V r = t->f(t);
  if (__builtin_expect(!VHASLAZY(r), 1) || (cache && !(t->flags & 1u) && !tl_no_cache && !((t->flags & 2u) && tl_in_init)))
    t->memo = r;
  return r;
}
static inline V tl_force_kl(tl_th *t, int cache) {
  if (__builtin_expect(t->memo != VNONE && (!t->f || (cache || !VHASLAZY(t->memo))), 1)) return t->memo;
  tl_keep_lazy++;
  V r = tl_force_c(t, cache);
  tl_keep_lazy--;
  return r;
}
static inline V tl_force(tl_th *t) { return tl_force_c(t, 1); }

void tl_assert(V cond, V msg);
V tl_merge(V f, V g);
V tl_isfinite(V s);
V tl_tostring(V v);
V tl_tostring_rec(const V *k, const V *v, size_t n);

typedef struct {
  int nsp, nci, nc, nap, nstut;
  int (*const *sp)(V *s0);
  int (*const *ap)(V *s0, V *s1);
  const int *ap_en;
  const unsigned char *ap_kind;
  const int *ap_stut;
  const int *os;
} tl_glive;

typedef struct {
  int nvars;
  const char *const *varnames;
  int ninv, nact, ninit;
  const char *const *invnames, *const *actnames, *const *initnames;
  int deadlock;
  void (*consts)(void);
  void (*init)(V *s0);
  void (*next)(V *s0, V *s1);
  int (*inv)(V *s0);
  int (*act)(V *s0, V *s1);
  int (*initprop)(V *s0);
  int nsym;
  void (*canon)(V *s);
  int nslots, nwords;
  const char *const *slotnames;
  const unsigned char *typed;
  int (*pack)(const V *s, uint32_t *w);
  void (*unpack)(const uint32_t *w, V *s);
  void (*boxall)(const V *s, V *b);
  int (*invb)(V *b);
  int nsites;
  const char *const *sitenames;
  int nmax;
  const char *const *maxnames;
  void (*maxv)(V *s0, int64_t *r);
  int (*canon_pack)(const V *s, uint32_t *w);
  int (*cons)(V *s0);
  int (*acons)(V *s0, V *s1);
  const tl_glive *glive;
  int (*invc)(V *s0, const V *p0);
  int noact;
  int nactops;
  const char *const *actopnames;
  V (*view)(V *s0);
  int (*reunbox)(V *s);
  const tl_lzf_desc *lzfs;
  const tl_lzt_fn *lzts;
} tl_model;

extern const tl_model tl_spec;
#ifdef TLAC_WORK
typedef struct {
  int has_cycle;
  int has_macro;
  int has_action;
  int burst_k;
  const char *cycle_work_name;
  const char *cycle_cost_name;
  const char *macro_work_name;
  const char *macro_idle_name;
  const char *action_work_name;
  int64_t (*cycle_work)(V *s0, V *s1);
  int64_t (*cycle_cost)(V *s0, V *s1);
  int64_t (*macro_work)(V *s0, V *s1);
  int (*macro_idle)(V *s0);
  int64_t (*action_work)(V *s0, V *s1);
} tl_work;
extern const tl_work tl_work_spec;
#endif
void tl_emit_init(V *s0);
void tl_emit(V *s0, V *s1);
void tl_emit_full(V *s0, V *s1);
void tl_emit_a(V *s0, V *s1, int a);
void tl_unassigned(V *s, int nvars);
void tl_unchanged_set(const V *s0, V *s1, const uint16_t *slots, int n);
void tl_unchanged_clr(V *s1, const uint16_t *slots, int n);
int tl_unchanged_chk(const V *s0, V *s1, const uint16_t *slots, int n, uint64_t *mask);
void tl_unchanged_undo(V *s1, const uint16_t *slots, uint64_t mask);
V tl_mbox(uint64_t m, const V *u, uint32_t n);
V tl_munbox(V v, const V *u, uint32_t n);
void tl_sort_univ(V *u, uint32_t n);
_Noreturn void tl_oot(const char *var);
static inline uint32_t *tl_fkeys(V f) {
  TL_ASSERT_NOT_LAZY(f);
  if (VRS(f)) return VD(rchunk(f)->shape);
  uint32_t *e = vp(f);
  return (e[0] & F_REC) ? VD(e[4]) : e + 4;
}
static inline uint32_t *tl_fvals(V f) {
  TL_ASSERT_NOT_LAZY(f);
  if (VRS(f)) return rs_vals(f);
  uint32_t *e = vp(f);
  return (e[0] & F_REC) ? e + 5 : e + 4 + e[1];
}
int tl_lpos(V k, const V *u, uint32_t n);
enum {
  CO_BOOL0 = 0, CO_BOOL1 = 1, CO_EMPTY_SET = 2, CO_EMPTY_SEQ = 3,
  CO_INT_SM = 4, CO_INT64 = 5, CO_ATOM = 6, CO_INTV = 7,
  CO_USER_NAT = 8, CO_USER_INT = 9, CO_USER_STR = 10, CO_USER_ANY = 11,
  CO_MK_SET = 12, CO_MK_SEQ = 13, CO_MK_FCN = 14, CO_MK_REC = 15,
  CO_SET_SEQS = 16, CO_SET_SUBSET = 17, CO_SET_UNION = 18, CO_SET_INTER = 19,
  CO_SET_DIFF = 20, CO_SET_FCNS = 21, CO_SET_PROD = 22, CO_SET_RCDS = 23,
  CO_STORE = 24
};
void tl_init_atoms(const char *const *strs, const uint32_t *str_ranks, uint32_t nstr, const char *const *mvs, const uint32_t *mv_ranks, uint32_t nmv, V *at, uint32_t *mv_ix, uint32_t *str_ix);
void tl_const_eval(const uint32_t *prog, size_t n, const V *atoms, uint32_t natoms, V *out, size_t nout);
extern void (*tl_error_hook)(int code, const char *msg, int local);
extern __thread uint32_t tl_actseq;
extern __thread const V *tl_phstate;
extern int tl_oskip;
extern __thread void (*tl_flush_hook)(void);
extern __thread void (*tl_nested_hook)(int code);
#endif
