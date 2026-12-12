#define _GNU_SOURCE
#include "tlac.h"
#include "fuzz_rt.h"
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FUZZ_TA_WORDS (1ull << 30)
#define FUZZ_PERS 0xFFFFFFFEu
#define FUZZ_STR_RING 16

__thread int tl_fuzz_site;
__thread uint32_t tl_fuzz_act_site_seq;
__thread int tl_fuzz_act_site;

typedef struct {
  uint32_t act_seq;
  int act_site;
  size_t slot_off;
} fuzz_succ_t;

static int model_ready;
static int init_status;
static int abort_on_err;
static int all_typed;
static int ns_stride;
static V *init_slots;
static size_t init_n, init_cap;
static tlac_fuzz_err init_err;

static __thread int thr_ready;
static __thread V *cur_slots;
static __thread V *next_s1;
static __thread V *box_tmp;
static __thread V **roots_buf;
static __thread uint32_t *pack_buf;
static __thread V *succ_slots;
static __thread size_t succ_slots_cap;
static __thread fuzz_succ_t *succs;
static __thread size_t succ_n, succ_cap;
static __thread uint32_t *step_ta;
static __thread uint64_t step_ta_top, step_ta_cap;
static __thread uint64_t cur_ta_end, succ_ta_end, reloc_base;
static __thread uint32_t last_act_seq;
static __thread int last_act_site;
static __thread tlac_fuzz_err last_err;
static __thread int in_guard;
static __thread jmp_buf err_jb;
static __thread char *str_ring[FUZZ_STR_RING];
static __thread size_t str_ring_cap[FUZZ_STR_RING];
static __thread unsigned str_ring_pos;

static uint32_t fuzz_plen(uint32_t w0, uint32_t n) {
  switch (w0 & 0xffu) {
  case K_MV: return 1;
  case K_BOOL: return 1;
  case K_INT: return 2;
  case K_STR: return 1;
  case K_SET: return n;
  case K_FCN: return (w0 & F_REC) ? n + 1 : 2 * n;
  default: return n;
  }
}

static void step_ta_need(uint64_t need) {
  if (need <= step_ta_cap) return;
  uint64_t nc = step_ta_cap ? step_ta_cap * 2 : 4096;
  while (nc < need) nc *= 2;
  uint32_t *p = realloc(step_ta, (size_t)nc * sizeof(uint32_t));
  if (!p) { perror("realloc"); abort(); }
  step_ta = p;
  step_ta_cap = nc;
}

static V stage_val(V v) {
  if (v == VNONE || v == VOOT || !(v & VT)) return v;
  uint64_t off = (uint64_t)(v & VIDX) << 2;
  if (off < cur_ta_end) return v;
  uint32_t *e = tl_ta + off;
  if (e[3] == FUZZ_PERS) return e[2];
  uint32_t w0 = e[0], kind = w0 & 0xffu, n = e[1];
  uint32_t pl = fuzz_plen(w0, n);
  uint64_t words = (4u + (uint64_t)pl + 3u) & ~3ull;
  uint64_t dst_off = step_ta_top;
  step_ta_need(dst_off + words);
  step_ta_top = dst_off + words;
  uint32_t *d = step_ta + dst_off;
  d[0] = w0;
  d[1] = n;
  d[2] = 0;
  d[3] = 0;
  if (kind == K_SET || kind == K_FCN || kind == K_LAZY) {
    for (uint32_t i = 0; i < pl; i++) {
      V child = stage_val(e[4 + i]);
      d = step_ta + dst_off;
      d[4 + i] = child;
    }
  } else if (pl) {
    memcpy(d + 4, e + 4, (size_t)pl * sizeof(uint32_t));
  }
  return VT | (kind << VKSHIFT) | (V)((reloc_base + dst_off) >> 2);
}

static void fail_trip(int status, int prop_idx, const char *prop_name, int code) {
  last_err.status = status;
  last_err.prop_idx = prop_idx;
  last_err.prop_name = prop_name;
  last_err.fail_code = code;
  if (abort_on_err) abort();
  if (in_guard) longjmp(err_jb, status);
}

static void fuzz_nested_hook(int code) {
  if (in_guard) {
    last_err.status = TLAC_ERR_RUNTIME;
    last_err.prop_idx = -1;
    last_err.prop_name = NULL;
    last_err.fail_code = code;
    if (abort_on_err) abort();
    longjmp(err_jb, TLAC_ERR_RUNTIME);
  }
  if (abort_on_err) abort();
}

static void ensure_thr(void) {
  if (thr_ready) return;
  tl_thread_init();
  int ns = tl_spec.nslots;
  int nv = tl_spec.nvars;
  int nw = tl_spec.nwords ? tl_spec.nwords : 1;
  cur_slots = calloc((size_t)(2 * ns), sizeof(V));
  next_s1 = calloc((size_t)(2 * ns), sizeof(V));
  box_tmp = calloc((size_t)(nv ? nv : 1), sizeof(V));
  roots_buf = calloc((size_t)(2 * ns), sizeof(V *));
  pack_buf = calloc((size_t)nw, sizeof(uint32_t));
  if (!cur_slots || !next_s1 || !box_tmp || !roots_buf || !pack_buf) { perror("calloc"); abort(); }
  thr_ready = 1;
}

static const char *site_to_action_name(int site) {
  if (site <= 0 || site >= tl_spec.nsites || !tl_spec.sitenames) return "";
  const char *s = tl_spec.sitenames[site];
  if (!s) return "";
  if (strncmp(s, "action ", 7) == 0) return s + 7;
  return s;
}

static int check_inv_state(V *s) {
  if (!tl_spec.ninv) return -1;
  int oot = 0;
  if (tl_spec.pack) {
    if (!tl_spec.pack(s, pack_buf)) oot = 1;
  } else if (tl_spec.typed) {
    for (int i = 0; i < tl_spec.nslots; i++) {
      if (tl_spec.typed[i] && s[i] == VOOT) { oot = 1; break; }
    }
  }
  if (oot && tl_spec.boxall && tl_spec.invb) {
    tl_spec.boxall(s, box_tmp);
    int k = tl_spec.invb(box_tmp);
    if (k < 0) return 0;
    return k;
  }
  return tl_spec.inv(s);
}

void tl_emit_init(V *s0) {
  int ns = tl_spec.nslots;
  for (int i = 0; i < ns; i++) {
    if (s0[i] == VNONE) fail_trip(TLAC_ERR_RUNTIME, -1, NULL, 256);
  }
  if (tl_spec.cons && !tl_spec.cons(s0)) return;
  int k = check_inv_state(s0);
  if (k >= 0) {
    const char *nm = (tl_spec.invnames && k < tl_spec.ninv) ? tl_spec.invnames[k] : NULL;
    fail_trip(TLAC_ERR_INV, k, nm, 12);
  }
  if (tl_spec.ninit) {
    k = tl_spec.initprop(s0);
    if (k >= 0) {
      const char *nm = (tl_spec.initnames && k < tl_spec.ninit) ? tl_spec.initnames[k] : NULL;
      fail_trip(TLAC_ERR_INITPROP, k, nm, 13);
    }
  }
  if (init_n == init_cap) {
    init_cap = init_cap ? init_cap * 2 : 16;
    init_slots = realloc(init_slots, init_cap * (size_t)ns_stride * sizeof(V));
    if (!init_slots) { perror("realloc"); abort(); }
  }
  V *dst = init_slots + init_n * (size_t)ns_stride;
  for (int i = 0; i < ns; i++) {
    V x = s0[i];
    if (tl_spec.typed && tl_spec.typed[i]) {
      dst[i] = x;
      dst[ns + i] = (x == VOOT) ? tl_persist(s0[ns + i]) : VNONE;
    } else {
      dst[i] = tl_persist(x);
      dst[ns + i] = VNONE;
    }
  }
  init_n++;
}

static void fuzz_emit_impl(V *s0, V *s1, int chk) {
  int ns = tl_spec.nslots;
  if (tl_actseq != tl_fuzz_act_site_seq) {
    tl_fuzz_act_site_seq = tl_actseq;
    tl_fuzz_act_site = tl_fuzz_site;
  }
  uint32_t aseq = tl_actseq;
  int asite = tl_fuzz_act_site;
  if (chk) {
    for (int i = 0; i < ns; i++) {
      if (s1[i] == VNONE) fail_trip(TLAC_ERR_RUNTIME, -1, NULL, 175);
    }
  }
  int skip = 0;
  if (tl_spec.cons) {
    uint64_t m = TL_MARK();
    if (!tl_spec.cons(s1) || !tl_spec.acons(s0, s1)) skip = 1;
    TL_REL0(m);
  }
  if (tl_spec.ninv) {
    uint64_t m = TL_MARK();
    int sp = tl_phase;
    const V *ss = tl_phstate;
    tl_phase = PH_INV;
    tl_phstate = s1;
    int k = check_inv_state(s1);
    tl_phase = sp;
    tl_phstate = ss;
    TL_REL0(m);
    if (k >= 0) {
      const char *nm = (tl_spec.invnames && k < tl_spec.ninv) ? tl_spec.invnames[k] : NULL;
      fail_trip(TLAC_ERR_INV, k, nm, 12);
    }
  }
  if (tl_spec.nact) {
    uint64_t m = TL_MARK();
    int sp = tl_phase;
    const V *ss = tl_phstate;
    tl_phase = PH_ACT;
    tl_phstate = s1;
    int k = tl_spec.act(s0, s1);
    tl_phase = sp;
    tl_phstate = ss;
    TL_REL0(m);
    if (k >= 0) {
      const char *nm = (tl_spec.actnames && k < tl_spec.nact) ? tl_spec.actnames[k] : NULL;
      fail_trip(TLAC_ERR_ACT, k, nm, 13);
    }
  }
  if (skip) return;
  if (succ_n == succ_cap) {
    succ_cap = succ_cap ? succ_cap * 2 : 32;
    succs = realloc(succs, succ_cap * sizeof(fuzz_succ_t));
    succ_slots_cap = succ_cap * (size_t)ns_stride;
    succ_slots = realloc(succ_slots, succ_slots_cap * sizeof(V));
    if (!succs || !succ_slots) { perror("realloc"); abort(); }
  }
  size_t off = succ_n * (size_t)ns_stride;
  V *dst = succ_slots + off;
  for (int i = 0; i < ns; i++) {
    V x = s1[i];
    if (tl_spec.typed && tl_spec.typed[i]) {
      dst[i] = x;
      dst[ns + i] = (x == VOOT) ? stage_val(s1[ns + i]) : VNONE;
    } else {
      dst[i] = stage_val(x);
      dst[ns + i] = VNONE;
    }
  }
  succs[succ_n].act_seq = aseq;
  succs[succ_n].act_site = asite;
  succs[succ_n].slot_off = off;
  succ_n++;
}

void tl_emit(V *s0, V *s1) { fuzz_emit_impl(s0, s1, 1); }

void tl_emit_full(V *s0, V *s1) { fuzz_emit_impl(s0, s1, 0); }

void tlac_fuzz_set_abort_on_error(int enable) { abort_on_err = enable ? 1 : 0; }

const tlac_fuzz_err *tlac_fuzz_last_error(void) { return &last_err; }

int tlac_fuzz_init_model(void) {
  if (model_ready) {
    ensure_thr();
    last_err = init_err;
    return init_status;
  }
  tl_rt_init();
  tl_nested_hook = fuzz_nested_hook;
  ns_stride = 2 * tl_spec.nslots;
  if (tl_spec.typed) {
    all_typed = 1;
    for (int i = 0; i < tl_spec.nslots; i++) {
      if (!tl_spec.typed[i]) { all_typed = 0; break; }
    }
  }
  ensure_thr();
  last_err = (tlac_fuzz_err){TLAC_OK, -1, NULL, 0};
  tl_transient = 0;
  in_guard = 1;
  int rc = setjmp(err_jb);
  if (rc == 0) {
    tl_spec.consts();
    tl_unassigned(cur_slots, tl_spec.nslots);
    tl_spec.init(cur_slots);
  }
  in_guard = 0;
  init_err = last_err;
  init_status = rc ? rc : (init_n == 0 ? TLAC_ERR_NO_INIT : TLAC_OK);
  if (init_status == TLAC_ERR_NO_INIT) {
    init_err.status = TLAC_ERR_NO_INIT;
    last_err = init_err;
  }
  model_ready = 1;
  return init_status;
}

size_t tlac_fuzz_init_count(void) { return init_n; }

int tlac_fuzz_reset(uint64_t pick) {
  if (!model_ready) {
    int rc = tlac_fuzz_init_model();
    if (rc != TLAC_OK) return rc;
  } else {
    ensure_thr();
  }
  if (init_n == 0) {
    last_err = (tlac_fuzz_err){TLAC_ERR_NO_INIT, -1, NULL, 0};
    return TLAC_ERR_NO_INIT;
  }
  tl_transient_begin();
  cur_ta_end = 0;
  succ_ta_end = 0;
  step_ta_top = 0;
  succ_n = 0;
  last_act_seq = 0;
  last_act_site = 0;
  last_err = (tlac_fuzz_err){TLAC_OK, -1, NULL, 0};
  size_t ix = (size_t)(pick % init_n);
  memcpy(cur_slots, init_slots + ix * (size_t)ns_stride, (size_t)ns_stride * sizeof(V));
  return TLAC_OK;
}

int tlac_fuzz_enumerate_next(void) {
  ensure_thr();
  tl_ta_top = cur_ta_end;
  succ_ta_end = cur_ta_end;
  reloc_base = cur_ta_end;
  step_ta_top = 0;
  succ_n = 0;
  last_err = (tlac_fuzz_err){TLAC_OK, -1, NULL, 0};
  tl_actseq = 0;
  tl_fuzz_site = 0;
  tl_fuzz_act_site_seq = 0;
  tl_fuzz_act_site = 0;
  tl_unassigned(next_s1, tl_spec.nslots);
  in_guard = 1;
  int rc = setjmp(err_jb);
  if (rc == 0) {
    tl_phase = PH_NEXT;
    tl_spec.next(cur_slots, next_s1);
    tl_phase = PH_NONE;
  } else {
    tl_phase = PH_NONE;
  }
  in_guard = 0;
  if (rc != 0) {
    tl_ta_top = cur_ta_end;
    succ_ta_end = cur_ta_end;
    succ_n = 0;
    return rc;
  }
  tl_ta_top = cur_ta_end;
  if (step_ta_top > 0) {
    if (cur_ta_end + step_ta_top > FUZZ_TA_WORDS) {
      fail_trip(TLAC_ERR_RUNTIME, -1, NULL, 75);
      return TLAC_ERR_RUNTIME;
    }
    memcpy(tl_ta + cur_ta_end, step_ta, (size_t)step_ta_top * sizeof(uint32_t));
    tl_ta_top = cur_ta_end + step_ta_top;
  }
  succ_ta_end = tl_ta_top;
  if (succ_n == 0 && tl_spec.deadlock) {
    last_err = (tlac_fuzz_err){TLAC_ERR_DEADLOCK, -1, NULL, 11};
    if (abort_on_err) abort();
    return TLAC_ERR_DEADLOCK;
  }
  return TLAC_OK;
}

size_t tlac_fuzz_next_count(void) { return succ_n; }

int tlac_fuzz_select_next(size_t idx) {
  ensure_thr();
  if (idx >= succ_n) return TLAC_ERR_RANGE;
  last_act_seq = succs[idx].act_seq;
  last_act_site = succs[idx].act_site;
  memcpy(cur_slots, succ_slots + succs[idx].slot_off, (size_t)ns_stride * sizeof(V));
  int ns = tl_spec.nslots;
  int nr = 0;
  for (int i = 0; i < ns; i++) {
    if (tl_spec.typed && tl_spec.typed[i]) {
      if (cur_slots[i] == VOOT) roots_buf[nr++] = &cur_slots[ns + i];
    } else {
      roots_buf[nr++] = &cur_slots[i];
    }
  }
  if (tl_ta_top != 0) tl_release_slow(0, roots_buf, nr);
  cur_ta_end = tl_ta_top;
  succ_ta_end = cur_ta_end;
  step_ta_top = 0;
  succ_n = 0;
  return TLAC_OK;
}

int tlac_fuzz_step(uint64_t pick) {
  int rc = tlac_fuzz_enumerate_next();
  if (rc != TLAC_OK) return rc;
  if (succ_n == 0) return TLAC_ERR_DEADLOCK;
  return tlac_fuzz_select_next((size_t)(pick % succ_n));
}

uint32_t tlac_fuzz_succ_act_seq(size_t idx) {
  return idx < succ_n ? succs[idx].act_seq : 0;
}

const char *tlac_fuzz_succ_act_name(size_t idx) {
  return idx < succ_n ? site_to_action_name(succs[idx].act_site) : "";
}

uint32_t tlac_fuzz_last_act_seq(void) { return last_act_seq; }

const char *tlac_fuzz_last_act_name(void) { return site_to_action_name(last_act_site); }

int tlac_fuzz_nvars(void) { return tl_spec.nvars; }

const char *tlac_fuzz_var_name(int var_idx) {
  if (var_idx < 0 || var_idx >= tl_spec.nvars) return NULL;
  return tl_spec.varnames[var_idx];
}

int tlac_fuzz_var_index(const char *name) {
  if (!name) return -1;
  for (int i = 0; i < tl_spec.nvars; i++) {
    if (strcmp(tl_spec.varnames[i], name) == 0) return i;
  }
  return -1;
}

static int box_slots_to(const V *slots, tlac_v *out, int cap) {
  int nv = tl_spec.nvars;
  int n = cap < nv ? cap : nv;
  if (n <= 0) return 0;
  if (tl_spec.boxall) {
    tl_spec.boxall(slots, box_tmp);
    memcpy(out, box_tmp, (size_t)n * sizeof(V));
  } else {
    memcpy(out, slots, (size_t)n * sizeof(V));
  }
  return n;
}

int tlac_fuzz_cur_vars(tlac_v *out, int cap) {
  ensure_thr();
  return box_slots_to(cur_slots, out, cap);
}

int tlac_fuzz_succ_vars(size_t succ_idx, tlac_v *out, int cap) {
  ensure_thr();
  if (succ_idx >= succ_n) return -1;
  return box_slots_to(succ_slots + succs[succ_idx].slot_off, out, cap);
}

tlac_v tlac_fuzz_cur_var(int var_idx) {
  ensure_thr();
  if (var_idx < 0 || var_idx >= tl_spec.nvars) return VNONE;
  if (tl_spec.boxall) {
    tl_spec.boxall(cur_slots, box_tmp);
    return box_tmp[var_idx];
  }
  return cur_slots[var_idx];
}

tlac_v tlac_fuzz_succ_var(size_t succ_idx, int var_idx) {
  ensure_thr();
  if (succ_idx >= succ_n || var_idx < 0 || var_idx >= tl_spec.nvars) return VNONE;
  const V *s = succ_slots + succs[succ_idx].slot_off;
  if (tl_spec.boxall) {
    tl_spec.boxall(s, box_tmp);
    return box_tmp[var_idx];
  }
  return s[var_idx];
}

int tlac_v_kind(tlac_v v) { return (int)VK(v); }

int tlac_v_bool(tlac_v v) { return truth(v); }

int64_t tlac_v_int(tlac_v v) { return int_of(v); }

size_t tlac_v_format(tlac_v v, char *buf, size_t cap) {
  char *tmp = NULL;
  size_t len = 0;
  FILE *f = open_memstream(&tmp, &len);
  if (!f) {
    if (buf && cap) buf[0] = 0;
    return 0;
  }
  tl_print(f, v);
  fclose(f);
  if (buf && cap) {
    size_t cp = len < cap - 1 ? len : cap - 1;
    memcpy(buf, tmp, cp);
    buf[cp] = 0;
  }
  free(tmp);
  return len;
}

const char *tlac_v_str(tlac_v v) {
  unsigned slot = str_ring_pos++ & (FUZZ_STR_RING - 1);
  char *tmp = NULL;
  size_t len = 0;
  FILE *f = open_memstream(&tmp, &len);
  if (!f) return "";
  tl_print(f, v);
  fclose(f);
  const char *src = tmp;
  size_t n = len;
  if (VK(v) == K_STR && n >= 2 && src[0] == '"' && src[n - 1] == '"') {
    src++;
    n -= 2;
  }
  if (n + 1 > str_ring_cap[slot]) {
    size_t nc = n + 1;
    if (nc < 64) nc = 64;
    char *p = realloc(str_ring[slot], nc);
    if (!p) { free(tmp); perror("realloc"); abort(); }
    str_ring[slot] = p;
    str_ring_cap[slot] = nc;
  }
  memcpy(str_ring[slot], src, n);
  str_ring[slot][n] = 0;
  free(tmp);
  return str_ring[slot];
}

size_t tlac_v_len(tlac_v v) {
  uint32_t k = VK(v);
  if (k == K_LAZY) v = set_force(v);
  k = VK(v);
  if (k == K_SET || k == K_FCN) return (size_t)VN(v);
  return 0;
}

tlac_v tlac_v_set_elem(tlac_v s, size_t idx) {
  if (VK(s) == K_LAZY) s = set_force(s);
  if (VK(s) != K_SET || idx >= VN(s)) return VNONE;
  return VD(s)[idx];
}

tlac_v tlac_v_fcn_key(tlac_v f, size_t idx) {
  if (VK(f) != K_FCN || idx >= VN(f)) return VNONE;
  return tl_fkeys(f)[idx];
}

tlac_v tlac_v_fcn_val(tlac_v f, size_t idx) {
  if (VK(f) != K_FCN || idx >= VN(f)) return VNONE;
  return tl_fvals(f)[idx];
}

int tlac_v_fcn_get(tlac_v f, tlac_v key, tlac_v *out) {
  if (VK(f) != K_FCN) return 0;
  uint32_t n = VN(f);
  const uint32_t *ks = tl_fkeys(f);
  const uint32_t *vs = tl_fvals(f);
  for (uint32_t i = 0; i < n; i++) {
    if (veq(ks[i], key)) {
      if (out) *out = vs[i];
      return 1;
    }
  }
  return 0;
}

int tlac_v_fcn_get_int(tlac_v f, int64_t key, tlac_v *out) {
  return tlac_v_fcn_get(f, v_int(key), out);
}

int tlac_v_rec_get(tlac_v r, const char *field, tlac_v *out) {
  if (!field) return 0;
  V k = tl_str_of(field, strlen(field));
  return tlac_v_fcn_get(r, k, out);
}

int tlac_v_eq(tlac_v a, tlac_v b) { return veq(a, b); }

uint64_t tlac_fuzz_heap_bytes(void) { return tl_val_bytes(); }
