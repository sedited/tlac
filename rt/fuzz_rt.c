#define _GNU_SOURCE
#include "tlac.h"
#include "fuzz_rt.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __linux__
#include <sys/prctl.h>
#endif
#include <sys/wait.h>
#include <unistd.h>

extern char **environ;

#ifdef __linux__
static void bfs_arm_pdeathsig(pid_t parent_pid) {
  if (parent_pid <= 1) return;
  (void)prctl(PR_SET_PDEATHSIG, SIGKILL);
  if (getppid() != parent_pid) _exit(128 + SIGKILL);
}
#endif

#if defined(__ELF__) && (defined(__GNUC__) || defined(__clang__))
extern int __llvm_profile_write_file(void) __attribute__((weak));
extern void __llvm_profile_set_filename(const char *) __attribute__((weak));
#endif

static void bfs_flush_llvm_profile(void) {
#if defined(__ELF__) && (defined(__GNUC__) || defined(__clang__))
  if (!__llvm_profile_write_file) return;
  const char *pat = getenv("LLVM_PROFILE_FILE");
  if (__llvm_profile_set_filename && pat && pat[0]) {
    char buf[4096];
    const char *p = strstr(pat, "%p");
    if (p) {
      size_t pre = (size_t)(p - pat);
      if (snprintf(buf, sizeof(buf), "%.*s%ld%s", (int)pre, pat, (long)getpid(), p + 2) < (int)sizeof(buf)) {
        __llvm_profile_set_filename(buf);
      }
    }
  }
  (void)__llvm_profile_write_file();
#endif
}

#define FUZZ_TA_LIMIT ((1ull << 30) - (1ull << 16))
#define FUZZ_PERS 0xFFFFFFFEu
#define FUZZ_STR_RING 16

__thread int tl_fuzz_site;
__thread uint32_t tl_fuzz_act_site_seq;
__thread int tl_fuzz_act_site;
__thread int tl_act_id = -1;

typedef struct {
  uint32_t act_seq;
  int act_site;
  int act_id;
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
static __thread uint64_t raw_succ_n;
static __thread uint32_t *step_ta;
static __thread uint64_t step_ta_top, step_ta_cap;
static __thread uint64_t cur_ta_end, succ_ta_end, reloc_base;
static __thread uint32_t last_act_seq;
static __thread int last_act_site;
static __thread int last_act_id = -1;
static int fuzz_stats_on;
static __thread int in_bfs_replay;
static __thread tlac_act_stat *f_stats;
static __thread uint64_t f_stats_expanded;
static __thread uint64_t f_stats_max_out;
static __thread int f_stats_complete;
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
#ifdef TLAC_LAZY_FCN
  if (e[0] & F_LAZY) return stage_val(fcn_force(v));
  if ((e[0] & 0xffu) == K_LAZY && ((e[0] >> 16) & 0xffu) == L_THUNK) return stage_val(tl_lzt_force(v, 1));
#endif
  uint32_t w0 = e[0], kind = w0 & 0xffu, n = e[1];
  uint32_t pl = fuzz_plen(w0, n);
  uint64_t words = (4u + (uint64_t)pl + 3u) & ~3ull;
  uint64_t dst_off = step_ta_top;
  step_ta_need(dst_off + words);
  step_ta_top = dst_off + words;
  uint32_t *d = step_ta + dst_off;
#ifdef TLAC_LAZY_FCN
  d[0] = w0 & ~F_HAS_LAZY;
#else
  d[0] = w0;
#endif
  d[1] = n;
  d[2] = 0;
  d[3] = 0;
  if (kind == K_SET || kind == K_FCN || kind == K_LAZY) {
    for (uint32_t i = 0; i < pl; i++) {
      V child = stage_val(tl_ta[off + 4 + i]);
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

static const char *act_to_name(int act_id, int site) {
  if (act_id >= 0 && act_id < tl_spec.nactops && tl_spec.actopnames && tl_spec.actopnames[act_id]) {
    return tl_spec.actopnames[act_id];
  }
  return site_to_action_name(site);
}

static void fuzz_stats_ensure(void) {
  if (f_stats) return;
  int na = tl_spec.nactops > 0 ? tl_spec.nactops : 1;
  f_stats = calloc((size_t)na, sizeof(tlac_act_stat));
  if (!f_stats) { perror("calloc"); abort(); }
}

static int check_inv_state(V *s) {
  if (!tl_spec.ninv) return -1;
  int oot = 0;
  if (tl_spec.pack) {
    if (!tl_spec.pack(s, pack_buf)) oot = 1;
  } else if (tl_spec.typed) {
    for (int i = 0; i < tl_spec.nslots; i++) {
      if (s[i] == VOOT) { oot = 1; break; }
    }
  }
  V *cs = s;
  V *rs = NULL;
  if (oot && tl_spec.reunbox) {
    int ns = tl_spec.nslots;
    rs = malloc(2 * (size_t)ns * sizeof(V));
    if (!rs) { perror("malloc"); abort(); }
    memcpy(rs, s, 2 * (size_t)ns * sizeof(V));
    if (tl_spec.reunbox(rs)) {
      int oot2 = 0;
      if (tl_spec.pack) {
        if (!tl_spec.pack(rs, pack_buf)) oot2 = 1;
      } else if (tl_spec.typed) {
        for (int i = 0; i < ns; i++) {
          if (rs[i] == VOOT) { oot2 = 1; break; }
        }
      }
      if (!oot2) { cs = rs; oot = 0; }
    }
  }
  int res;
  if (oot && tl_spec.boxall && tl_spec.invb) {
    tl_spec.boxall(s, box_tmp);
    int k = tl_spec.invb(box_tmp);
    res = k < 0 ? 0 : k;
  } else {
    res = tl_spec.inv(cs);
  }
  free(rs);
  return res;
}

void tl_emit_init(V *s0) {
  int ns = tl_spec.nslots;
  for (int i = 0; i < ns; i++) {
    if (s0[i] == VNONE) fail_trip(TLAC_ERR_RUNTIME, -1, NULL, 256);
  }
#ifdef TLAC_LAZY_FCN
  int sv_ii = tl_in_init;
  tl_in_init = 0;
  for (int i = 0; i < ns; i++) {
    if (s0[i] == VOOT) {
      if ((s0[ns + i] & VT) && s0[ns + i] != VNONE) s0[ns + i] = tl_persist(s0[ns + i]);
    } else if ((!tl_spec.typed || !tl_spec.typed[i]) && (s0[i] & VT)) {
      s0[i] = tl_persist(s0[i]);
    }
  }
#endif
  int skip = (tl_spec.cons && !tl_spec.cons(s0)) ? 1 : 0;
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
  if (skip) {
#ifdef TLAC_LAZY_FCN
    tl_in_init = sv_ii;
#endif
    return;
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
      dst[ns + i] = (x == VOOT) ? tl_persist(tl_norm_state(s0[ns + i])) : VNONE;
    } else if (x == VOOT) {
      dst[i] = VOOT;
      dst[ns + i] = tl_persist(tl_norm_state(s0[ns + i]));
    } else {
      dst[i] = tl_persist(tl_norm_state(x));
      dst[ns + i] = VNONE;
    }
  }
  init_n++;
#ifdef TLAC_LAZY_FCN
  tl_in_init = sv_ii;
#endif
}

static void fuzz_emit_impl(V *s0, V *s1, int chk) {
  int ns = tl_spec.nslots;
  if (tl_actseq != tl_fuzz_act_site_seq) {
    tl_fuzz_act_site_seq = tl_actseq;
    tl_fuzz_act_site = tl_fuzz_site;
  }
  uint32_t aseq = tl_actseq;
  int asite = tl_fuzz_act_site;
  int aid = tl_act_id;
  raw_succ_n++;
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
    } else if (x == VOOT) {
      dst[i] = VOOT;
      dst[ns + i] = stage_val(s1[ns + i]);
    } else {
      dst[i] = stage_val(x);
      dst[ns + i] = VNONE;
    }
  }
  succs[succ_n].act_seq = aseq;
  succs[succ_n].act_site = asite;
  succs[succ_n].act_id = aid;
  succs[succ_n].slot_off = off;
  succ_n++;
}

void tl_emit(V *s0, V *s1) { fuzz_emit_impl(s0, s1, 1); }

void tl_emit_full(V *s0, V *s1) { fuzz_emit_impl(s0, s1, 0); }

void tl_emit_a(V *s0, V *s1, int a) { (void)a; fuzz_emit_impl(s0, s1, 1); }

void tlac_fuzz_set_abort_on_error(int enable) { abort_on_err = enable ? 1 : 0; }

const tlac_fuzz_err *tlac_fuzz_last_error(void) { return &last_err; }

int tlac_fuzz_init_model(void) {
  if (model_ready) {
    ensure_thr();
    last_err = init_err;
    return init_status;
  }
  if (tl_spec.view) {
    init_status = TLAC_ERR_UNSUPPORTED;
    init_err = (tlac_fuzz_err){TLAC_ERR_UNSUPPORTED, -1, NULL, 0};
    last_err = init_err;
    model_ready = 1;
    return init_status;
  }
  tl_rt_init();
  const char *se = getenv("TLAC_STATS");
  if (se && *se && strcmp(se, "0") != 0) fuzz_stats_on = 1;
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
#ifdef TLAC_LAZY_FCN
  if (rc != 0) { tl_keep_lazy = 0; tl_in_init = 0; tl_no_cache = 0; }
#endif
  if (rc == 0) {
    tl_spec.consts();
    tl_unassigned(cur_slots, tl_spec.nslots);
    tl_spec.init(cur_slots);
  }
  in_guard = 0;
  init_err = last_err;
  init_status = rc ? rc : (init_n == 0 ? TLAC_ERR_NO_INIT : TLAC_OK);
  if (init_status == TLAC_OK && tl_spec.noact) {
    init_status = TLAC_ERR_RUNTIME;
    init_err = (tlac_fuzz_err){TLAC_ERR_RUNTIME, -1, NULL, 75};
    last_err = init_err;
    if (abort_on_err) abort();
  } else if (init_status == TLAC_ERR_NO_INIT) {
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
  raw_succ_n = 0;
  last_act_seq = 0;
  last_act_site = 0;
  last_act_id = -1;
  last_err = (tlac_fuzz_err){TLAC_OK, -1, NULL, 0};
  size_t ix = (size_t)(pick % init_n);
  memcpy(cur_slots, init_slots + ix * (size_t)ns_stride, (size_t)ns_stride * sizeof(V));
  return TLAC_OK;
}

int tlac_fuzz_enumerate_next(void) {
  ensure_thr();
  TL_REL0(cur_ta_end);
  succ_ta_end = cur_ta_end;
  reloc_base = cur_ta_end;
  step_ta_top = 0;
  succ_n = 0;
  raw_succ_n = 0;
  last_err = (tlac_fuzz_err){TLAC_OK, -1, NULL, 0};
  tl_actseq = 0;
  tl_fuzz_site = 0;
  tl_fuzz_act_site_seq = 0;
  tl_fuzz_act_site = 0;
  tl_act_id = -1;
  tl_unassigned(next_s1, tl_spec.nslots);
  in_guard = 1;
  int rc = setjmp(err_jb);
#ifdef TLAC_LAZY_FCN
  if (rc != 0) { tl_keep_lazy = 0; tl_in_init = 0; tl_no_cache = 0; }
#endif
  if (rc == 0) {
    tl_ep_reset();
    tl_phase = PH_NEXT;
    tl_spec.next(cur_slots, next_s1);
    tl_phase = PH_NONE;
  } else {
    tl_phase = PH_NONE;
  }
  in_guard = 0;
  if (rc != 0) {
    TL_REL0(cur_ta_end);
    succ_ta_end = cur_ta_end;
    succ_n = 0;
    return rc;
  }
  TL_REL0(cur_ta_end);
  if (step_ta_top > 0) {
    if (cur_ta_end + step_ta_top > FUZZ_TA_LIMIT) {
      fail_trip(TLAC_ERR_RUNTIME, -1, NULL, 75);
      return TLAC_ERR_RUNTIME;
    }
    memcpy(tl_ta + cur_ta_end, step_ta, (size_t)step_ta_top * sizeof(uint32_t));
    tl_ta_top = cur_ta_end + step_ta_top;
  }
  succ_ta_end = tl_ta_top;
  if (raw_succ_n == 0 && tl_spec.deadlock) {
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
  last_act_id = succs[idx].act_id;
  if (__builtin_expect(fuzz_stats_on && !in_bfs_replay, 0)) {
    fuzz_stats_ensure();
    if (last_act_id >= 0 && last_act_id < tl_spec.nactops) f_stats[last_act_id].hits++;
  }
  memcpy(cur_slots, succ_slots + succs[idx].slot_off, (size_t)ns_stride * sizeof(V));
  int ns = tl_spec.nslots;
  int nr = 0;
  for (int i = 0; i < ns; i++) {
    if (tl_spec.typed && tl_spec.typed[i]) {
      if (cur_slots[i] == VOOT && cur_slots[ns + i] != VNONE) roots_buf[nr++] = &cur_slots[ns + i];
    } else if (cur_slots[i] == VOOT) {
      if (cur_slots[ns + i] != VNONE) roots_buf[nr++] = &cur_slots[ns + i];
    } else {
      roots_buf[nr++] = &cur_slots[i];
    }
  }
  if (tl_ta_top != 0) tl_release_slow(0, roots_buf, nr);
  cur_ta_end = tl_ta_top;
  succ_ta_end = cur_ta_end;
  step_ta_top = 0;
  succ_n = 0;
  raw_succ_n = 0;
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
  return idx < succ_n ? act_to_name(succs[idx].act_id, succs[idx].act_site) : "";
}

uint32_t tlac_fuzz_last_act_seq(void) { return last_act_seq; }

const char *tlac_fuzz_last_act_name(void) { return act_to_name(last_act_id, last_act_site); }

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

typedef struct {
  uint32_t from;
  uint32_t to;
  uint32_t succ_idx;
  uint32_t act_seq;
  int act_site;
  int act_id;
  uint8_t is_tree;
} bfs_edge_t;

typedef struct {
  int act_id;
  uint64_t h;
  size_t w_off;
} bfs_se_t;

static __thread const uint32_t *bfs_se_w;
static __thread size_t bfs_se_kw;

static inline int bfs_se_cmp_core(const bfs_se_t *a, const bfs_se_t *b, const uint32_t *wb, size_t kw) {
  if (a->act_id != b->act_id) return a->act_id < b->act_id ? -1 : 1;
  if (a->h != b->h) return a->h < b->h ? -1 : 1;
  return memcmp(wb + a->w_off, wb + b->w_off, kw * sizeof(uint32_t));
}

static int bfs_se_qcmp(const void *pa, const void *pb) {
  return bfs_se_cmp_core((const bfs_se_t *)pa, (const bfs_se_t *)pb, bfs_se_w, bfs_se_kw);
}

static void bfs_stats_commit(bfs_se_t *eb, const uint32_t *wb, size_t n, size_t kw) {
  fuzz_stats_ensure();
  f_stats_expanded++;
  if (n == 0) return;
  if (n <= 32) {
    for (size_t i = 1; i < n; i++) {
      bfs_se_t cur = eb[i];
      size_t j = i;
      while (j > 0 && bfs_se_cmp_core(&eb[j - 1], &cur, wb, kw) > 0) {
        eb[j] = eb[j - 1];
        j--;
      }
      eb[j] = cur;
    }
  } else {
    bfs_se_w = wb;
    bfs_se_kw = kw;
    qsort(eb, n, sizeof(bfs_se_t), bfs_se_qcmp);
  }
  int na = tl_spec.nactops;
  uint64_t state_edges = 0;
  size_t i = 0;
  while (i < n) {
    int a = eb[i].act_id;
    size_t j = i + 1;
    uint64_t dist = 1;
    while (j < n && eb[j].act_id == a) {
      if (eb[j].h != eb[j - 1].h ||
          memcmp(wb + eb[j].w_off, wb + eb[j - 1].w_off, kw * sizeof(uint32_t)) != 0) {
        dist++;
      }
      j++;
    }
    uint64_t raw = (uint64_t)(j - i);
    if (a >= 0 && a < na) {
      f_stats[a].hits += raw;
      f_stats[a].edges += dist;
      f_stats[a].pairs += 1;
      if (dist > 1) f_stats[a].nondet_pairs += 1;
      if (dist > f_stats[a].max_branch) f_stats[a].max_branch = dist;
    }
    state_edges += dist;
    i = j;
  }
  if (state_edges > f_stats_max_out) f_stats_max_out = state_edges;
}

static inline uint64_t bfs_mix64(uint64_t k) {
  k ^= k >> 30;
  k *= 0xbf58476d1ce4e5b9ull;
  k ^= k >> 27;
  k *= 0x94d049bb133111ebull;
  return k ^ (k >> 31);
}

static uint64_t bfs_hash_key(const uint32_t *w, size_t kw) {
  if (kw == 1) return bfs_mix64((uint64_t)w[0]);
  if (kw == 2) return bfs_mix64((uint64_t)w[0] | ((uint64_t)w[1] << 32));
  uint64_t h = 0x9e3779b97f4a7c15ull ^ (uint64_t)kw;
  size_t i = 0;
  for (; i + 1 < kw; i += 2) {
    uint64_t x = (uint64_t)w[i] | ((uint64_t)w[i + 1] << 32);
    h = bfs_mix64(h ^ x);
  }
  if (i < kw) h = bfs_mix64(h ^ (uint64_t)w[i]);
  return h;
}

static int bfs_encode_state(const V *s, uint32_t *out, int use_pack) {
  int ns = tl_spec.nslots;
  if (use_pack) {
    if (tl_spec.pack(s, out)) return 1;
    if (tl_spec.reunbox) {
      V *rs = malloc(2 * (size_t)ns * sizeof(V));
      if (!rs) { perror("malloc"); abort(); }
      memcpy(rs, s, 2 * (size_t)ns * sizeof(V));
      int ok = tl_spec.reunbox(rs) && tl_spec.pack(rs, out);
      free(rs);
      if (ok) return 1;
    }
    return 0;
  }
  for (int i = 0; i < ns; i++) {
    V x = s[i];
    if (tl_spec.typed && tl_spec.typed[i]) {
      out[i] = x;
      out[ns + i] = (x == VOOT) ? tl_persist(tl_norm_state(s[ns + i])) : VNONE;
    } else if (x == VOOT) {
      out[i] = VOOT;
      out[ns + i] = tl_persist(tl_norm_state(s[ns + i]));
    } else {
      out[i] = tl_persist(tl_norm_state(x));
      out[ns + i] = VNONE;
    }
  }
  return 1;
}

static void bfs_decode_state(const uint32_t *key, V *dst, int use_pack) {
  int ns = tl_spec.nslots;
  if (use_pack) {
    tl_spec.unpack(key, dst);
    for (int i = 0; i < ns; i++) dst[ns + i] = VNONE;
  } else {
    memcpy(dst, key, (size_t)ns_stride * sizeof(V));
  }
}

static uint32_t bfs_ht_find(const uint32_t *ht, size_t ht_cap, const uint32_t *keys,
                            size_t kw, const uint32_t *key, uint64_t h) {
  size_t mask = ht_cap - 1;
  size_t pos = (size_t)h & mask;
  for (;;) {
    uint32_t e = ht[pos];
    if (e == 0) return UINT32_MAX;
    uint32_t id = e - 1;
    if (memcmp(keys + (size_t)id * kw, key, kw * sizeof(uint32_t)) == 0) return id;
    pos = (pos + 1) & mask;
  }
}

static void bfs_ht_insert(uint32_t *ht, size_t ht_cap, const uint32_t *keys,
                          size_t kw, uint32_t id, uint64_t h) {
  size_t mask = ht_cap - 1;
  size_t pos = (size_t)h & mask;
  while (ht[pos] != 0) pos = (pos + 1) & mask;
  ht[pos] = id + 1;
  (void)keys;
  (void)kw;
}

static uint32_t *bfs_ht_grow(uint32_t *ht, size_t *ht_cap_p, const uint32_t *keys,
                             size_t kw, size_t n_states) {
  size_t ncap = (*ht_cap_p) ? (*ht_cap_p) * 2 : 1024;
  uint32_t *nht = calloc(ncap, sizeof(uint32_t));
  if (!nht) { perror("calloc"); abort(); }
  for (size_t i = 0; i < n_states; i++) {
    uint64_t h = bfs_hash_key(keys + i * kw, kw);
    bfs_ht_insert(nht, ncap, keys, kw, (uint32_t)i, h);
  }
  free(ht);
  *ht_cap_p = ncap;
  return nht;
}

typedef struct {
  uint8_t is_init;
  uint32_t idx;
  uint32_t weight;
} bfs_behav_t;

typedef struct {
  size_t behaviours;
  size_t skipped_behaviours;
  size_t steps;
  int rc;
  int err_status;
  int err_prop_idx;
  int err_code;
  uint64_t payload;
} bfs_wres_t;

static uint64_t bfs_calls;
static int bfs_child;
static uint64_t bfs_child_call;
static size_t bfs_child_idx, bfs_child_tot;
static int bfs_child_fd = -1, bfs_child_out = -1, bfs_child_err = -1;
static char bfs_child_sig[192];

__attribute__((constructor)) static void bfs_child_ctor(void) {
#ifdef __linux__
  const char *pp = getenv("TLAC_BFS_PARENT_PID");
  if (pp) bfs_arm_pdeathsig((pid_t)strtol(pp, NULL, 10));
#endif
  const char *fd = getenv("TLAC_BFS_RES_FD");
  const char *sh = getenv("TLAC_BFS_SHARD");
  const char *cl = getenv("TLAC_BFS_CALL");
  if (!fd || !sh || !cl) return;
  unsigned long long i, t, c;
  char sig[192];
  if (sscanf(sh, "%llu/%llu", &i, &t) != 2 || sscanf(cl, "%llu/%191s", &c, sig) != 2) return;
  bfs_child_fd = atoi(fd);
  bfs_child_idx = (size_t)i;
  bfs_child_tot = (size_t)t;
  bfs_child_call = c;
  snprintf(bfs_child_sig, sizeof(bfs_child_sig), "%s", sig);
  unsetenv("TLAC_BFS_RES_FD");
  unsetenv("TLAC_BFS_SHARD");
  unsetenv("TLAC_BFS_CALL");
  unsetenv("TLAC_BFS_JOBS");
  bfs_child_out = dup(STDOUT_FILENO);
  bfs_child_err = dup(STDERR_FILENO);
  int nul = open("/dev/null", O_WRONLY);
  if (bfs_child_out < 0 || bfs_child_err < 0 || nul < 0) _exit(126);
  dup2(nul, STDOUT_FILENO);
  dup2(nul, STDERR_FILENO);
  close(nul);
  bfs_child = 1;
}

static void bfs_call_sig(char *buf, size_t cap, const tlac_bfs_opts *o, size_t n_states, size_t n_behavs,
                         int cbs) {
  snprintf(buf, cap, "%zu:%zu:%zu:%d:%d:%d:%d:%zu:%zu", o->max_states, o->max_depth, o->max_edges,
           o->cover_all_edges, cbs, o->save != NULL, o->merge != NULL, n_states, n_behavs);
}

static const char *err_prop_name(int status, int idx) {
  if (idx < 0) return NULL;
  if (status == TLAC_ERR_INV && tl_spec.invnames && idx < tl_spec.ninv) return tl_spec.invnames[idx];
  if (status == TLAC_ERR_ACT && tl_spec.actnames && idx < tl_spec.nact) return tl_spec.actnames[idx];
  if (status == TLAC_ERR_INITPROP && tl_spec.initnames && idx < tl_spec.ninit) return tl_spec.initnames[idx];
  return NULL;
}

typedef struct {
  char *buf;
  size_t len;
  size_t cap;
} bfs_obuf_t;

static void bfs_obuf_append(bfs_obuf_t *b, const char *data, size_t n) {
  if (n == 0) return;
  if (b->len + n > b->cap) {
    size_t nc = b->cap ? b->cap * 2 : 4096;
    while (nc < b->len + n) nc *= 2;
    b->buf = realloc(b->buf, nc);
    if (!b->buf) { perror("realloc"); abort(); }
    b->cap = nc;
  }
  memcpy(b->buf + b->len, data, n);
  b->len += n;
}

static void bfs_write_all(int fd, const void *buf, size_t n) {
  const char *p = (const char *)buf;
  size_t off = 0;
  while (off < n) {
    ssize_t r = write(fd, p + off, n - off);
    if (r < 0) {
      if (errno == EINTR) continue;
      break;
    }
    off += (size_t)r;
  }
}

static void bfs_send_result(int fd, bfs_wres_t *wr, const tlac_bfs_opts *opts, void *ctx) {
  void *pb = NULL;
  size_t pn = opts->save ? opts->save(ctx, &pb) : 0;
  wr->err_status = last_err.status;
  wr->err_prop_idx = last_err.prop_idx;
  wr->err_code = last_err.fail_code;
  wr->payload = pb ? pn : 0;
  fflush(stdout);
  fflush(stderr);
  bfs_write_all(fd, wr, sizeof(*wr));
  if (wr->payload) bfs_write_all(fd, pb, pn);
  free(pb);
  close(fd);
}

static size_t bfs_parse_jobs(void) {
  const char *e = getenv("TLAC_BFS_JOBS");
  if (!e || !*e) return 1;
  char *end = NULL;
  unsigned long long v = strtoull(e, &end, 10);
  if (end == e || v <= 1) return 1;
  if (v > 256) v = 256;
  return (size_t)v;
}

static int bfs_parse_shard(size_t *idx_out, size_t *total_out) {
  const char *e = getenv("TLAC_BFS_SHARD");
  if (!e || !*e) return 0;
  char *slash = NULL;
  unsigned long long idx = strtoull(e, &slash, 10);
  if (slash == e || !slash || *slash != '/') return 0;
  char *end = NULL;
  unsigned long long tot = strtoull(slash + 1, &end, 10);
  if (end == slash + 1 || tot == 0 || idx >= tot) return 0;
  *idx_out = (size_t)idx;
  *total_out = (size_t)tot;
  return 1;
}

static int bfs_is_single_threaded(void) {
  FILE *f = fopen("/proc/self/status", "r");
  if (!f) return 1;
  char line[256];
  int threads = 1;
  while (fgets(line, sizeof(line), f)) {
    if (strncmp(line, "Threads:", 8) == 0) {
      threads = atoi(line + 8);
      break;
    }
  }
  fclose(f);
  return threads <= 1;
}

static char **bfs_read_self_argv(void) {
  int fd = open("/proc/self/cmdline", O_RDONLY);
  if (fd < 0) return NULL;
  size_t cap = 4096, len = 0;
  char *buf = malloc(cap);
  if (!buf) { close(fd); return NULL; }
  for (;;) {
    if (len + 1024 > cap) {
      cap *= 2;
      char *nb = realloc(buf, cap);
      if (!nb) { free(buf); close(fd); return NULL; }
      buf = nb;
    }
    ssize_t n = read(fd, buf + len, cap - len - 1);
    if (n < 0) {
      if (errno == EINTR) continue;
      free(buf); close(fd); return NULL;
    }
    if (n == 0) break;
    len += (size_t)n;
  }
  close(fd);
  if (len == 0) { free(buf); return NULL; }
  buf[len] = 0;
  size_t argc = 0;
  for (size_t i = 0; i < len; ) {
    argc++;
    while (i < len && buf[i] != 0) i++;
    i++;
  }
  char **argv = malloc((argc + 2) * sizeof(char *));
  if (!argv) { free(buf); return NULL; }
  argv[0] = buf;
  size_t ai = 1;
  for (size_t i = 0; i < len; ) {
    argv[ai++] = buf + i;
    while (i < len && buf[i] != 0) i++;
    i++;
  }
  argv[ai] = NULL;
  return argv;
}

static void bfs_free_self_argv(char **argv) {
  if (!argv) return;
  free(argv[0]);
  free(argv);
}

static char **bfs_build_child_env(size_t w, size_t jobs, int res_fd, uint64_t call, const char *sig) {
  size_t n = 0;
  if (environ) while (environ[n]) n++;
  char **envp = malloc((n + 5) * sizeof(char *));
  if (!envp) { perror("malloc"); abort(); }
  size_t out = 0;
  for (size_t i = 0; i < n; i++) {
    if (strncmp(environ[i], "TLAC_BFS_JOBS=", 14) == 0) continue;
    if (strncmp(environ[i], "TLAC_BFS_SHARD=", 15) == 0) continue;
    if (strncmp(environ[i], "TLAC_BFS_RES_FD=", 16) == 0) continue;
    if (strncmp(environ[i], "TLAC_BFS_CALL=", 14) == 0) continue;
    if (strncmp(environ[i], "TLAC_BFS_PARENT_PID=", 20) == 0) continue;
    envp[out++] = environ[i];
  }
  char *s_shard = malloc(64);
  char *s_fd = malloc(32);
  char *s_call = malloc(256);
  char *s_ppid = malloc(48);
  if (!s_shard || !s_fd || !s_call || !s_ppid) { perror("malloc"); abort(); }
  snprintf(s_ppid, 48, "TLAC_BFS_PARENT_PID=%ld", (long)getpid());
  snprintf(s_shard, 64, "TLAC_BFS_SHARD=%zu/%zu", w, jobs);
  snprintf(s_fd, 32, "TLAC_BFS_RES_FD=%d", res_fd);
  snprintf(s_call, 256, "TLAC_BFS_CALL=%llu/%s", (unsigned long long)call, sig);
  envp[out++] = s_shard;
  envp[out++] = s_fd;
  envp[out++] = s_call;
  envp[out++] = s_ppid;
  envp[out] = NULL;
  return envp;
}

static void bfs_free_child_env(char **envp) {
  if (!envp) return;
  size_t n = 0;
  while (envp[n]) n++;
  if (n >= 4) {
    free(envp[n - 4]);
    free(envp[n - 3]);
    free(envp[n - 2]);
    free(envp[n - 1]);
  }
  free(envp);
}

static void bfs_compute_partition(const bfs_behav_t *behavs, size_t n_behavs, uint64_t total_weight,
                                  size_t jobs, size_t *starts, size_t *ends) {
  size_t cur_i = 0;
  uint64_t done_w = 0;
  for (size_t w = 0; w < jobs; w++) {
    starts[w] = cur_i;
    if (w + 1 == jobs) {
      ends[w] = n_behavs;
    } else {
      size_t max_end = n_behavs - (jobs - 1 - w);
      uint64_t target = (total_weight * (w + 1)) / jobs;
      size_t j = cur_i + 1;
      done_w += behavs[cur_i].weight;
      while (j < max_end && done_w < target) {
        done_w += behavs[j].weight;
        j++;
      }
      ends[w] = j;
      cur_i = j;
    }
  }
}

static int bfs_replay_init_one(size_t i, const uint32_t *bfs_keys, size_t kw, int use_pack,
                               const uint32_t *bfs_psucc, tlac_bfs_reset_fn on_reset,
                               void *ctx, size_t *behaviours, size_t *skipped) {
  tl_transient_begin();
  cur_ta_end = 0;
  succ_ta_end = 0;
  step_ta_top = 0;
  succ_n = 0;
  last_act_seq = 0;
  last_act_site = 0;
  bfs_decode_state(bfs_keys + i * kw, cur_slots, use_pack);
  (*behaviours)++;
  if (on_reset) {
    int cb_rc = on_reset(ctx, bfs_psucc[i]);
    if (cb_rc == TLAC_BFS_CB_SKIP) {
      (*skipped)++;
      return TLAC_OK;
    }
    if (cb_rc != TLAC_BFS_CB_OK) return cb_rc;
  }
  return TLAC_OK;
}

static int bfs_replay_edge_one(const bfs_edge_t *e, const uint32_t *bfs_keys, size_t kw, int use_pack,
                               const uint32_t *bfs_parent, const uint32_t *bfs_psucc,
                               const uint32_t *bfs_pseq, const int *bfs_psite, const int *bfs_paid,
                               uint32_t **path_states_p, uint32_t **path_succs_p,
                               uint32_t **path_seqs_p, int **path_sites_p, int **path_aids_p, size_t *path_cap_p,
                               tlac_bfs_reset_fn on_reset, tlac_bfs_step_fn on_step, void *ctx,
                               size_t *behaviours, size_t *skipped, size_t *steps) {
  size_t plen = 1;
  uint32_t cur = e->from;
  while (bfs_parent[cur] != UINT32_MAX) {
    plen++;
    cur = bfs_parent[cur];
  }
  uint32_t root_id = cur;
  if (plen + 1 > *path_cap_p) {
    size_t ncap = *path_cap_p;
    while (plen + 1 > ncap) ncap *= 2;
    *path_states_p = realloc(*path_states_p, ncap * sizeof(uint32_t));
    *path_succs_p = realloc(*path_succs_p, ncap * sizeof(uint32_t));
    *path_seqs_p = realloc(*path_seqs_p, ncap * sizeof(uint32_t));
    *path_sites_p = realloc(*path_sites_p, ncap * sizeof(int));
    *path_aids_p = realloc(*path_aids_p, ncap * sizeof(int));
    if (!*path_states_p || !*path_succs_p || !*path_seqs_p || !*path_sites_p || !*path_aids_p) { perror("realloc"); abort(); }
    *path_cap_p = ncap;
  }
  uint32_t *path_states = *path_states_p;
  uint32_t *path_succs = *path_succs_p;
  uint32_t *path_seqs = *path_seqs_p;
  int *path_sites = *path_sites_p;
  int *path_aids = *path_aids_p;

  path_states[plen] = e->to;
  path_succs[plen - 1] = e->succ_idx;
  path_seqs[plen - 1] = e->act_seq;
  path_sites[plen - 1] = e->act_site;
  path_aids[plen - 1] = e->act_id;
  cur = e->from;
  for (size_t p = plen - 1; p > 0; p--) {
    path_states[p] = cur;
    path_succs[p - 1] = bfs_psucc[cur];
    path_seqs[p - 1] = bfs_pseq[cur];
    path_sites[p - 1] = bfs_psite[cur];
    path_aids[p - 1] = bfs_paid[cur];
    cur = bfs_parent[cur];
  }
  path_states[0] = root_id;

  tl_transient_begin();
  cur_ta_end = 0;
  succ_ta_end = 0;
  step_ta_top = 0;
  succ_n = 0;
  last_act_seq = 0;
  last_act_site = 0;
  bfs_decode_state(bfs_keys + (size_t)root_id * kw, cur_slots, use_pack);
  (*behaviours)++;

  if (on_reset) {
    int cb_rc = on_reset(ctx, bfs_psucc[root_id]);
    if (cb_rc == TLAC_BFS_CB_SKIP) {
      (*skipped)++;
      return TLAC_OK;
    }
    if (cb_rc != TLAC_BFS_CB_OK) return cb_rc;
  }

  for (size_t p = 0; p < plen; p++) {
    uint32_t nxt = path_states[p + 1];
    const char *aname = act_to_name(path_aids[p], path_sites[p]);
    if (nxt != UINT32_MAX) {
      TL_REL0(0);
      cur_ta_end = 0;
      succ_ta_end = 0;
      succ_n = 0;
      bfs_decode_state(bfs_keys + (size_t)nxt * kw, cur_slots, use_pack);
      last_act_seq = path_seqs[p];
      last_act_site = path_sites[p];
      last_act_id = path_aids[p];
    } else {
      int rc = tlac_fuzz_enumerate_next();
      if (rc != TLAC_OK) return rc;
      aname = tlac_fuzz_succ_act_name(path_succs[p]);
      rc = tlac_fuzz_select_next(path_succs[p]);
      if (rc != TLAC_OK) return rc;
    }
    (*steps)++;
    if (on_step) {
      int cb_rc = on_step(ctx, aname, p + 1, path_succs[p]);
      if (cb_rc == TLAC_BFS_CB_SKIP) {
        (*skipped)++;
        return TLAC_OK;
      }
      if (cb_rc != TLAC_BFS_CB_OK) return cb_rc;
    }
  }
  return TLAC_OK;
}

static int bfs_replay_range(const bfs_behav_t *behavs, size_t b0, size_t b1,
                            const uint32_t *bfs_keys, size_t kw, int use_pack,
                            const uint32_t *bfs_parent, const uint32_t *bfs_psucc,
                            const uint32_t *bfs_pseq, const int *bfs_psite, const int *bfs_paid,
                            const bfs_edge_t *bfs_edges,
                            uint32_t **path_states_p, uint32_t **path_succs_p,
                            uint32_t **path_seqs_p, int **path_sites_p, int **path_aids_p, size_t *path_cap_p,
                            tlac_bfs_reset_fn on_reset, tlac_bfs_step_fn on_step, void *ctx,
                            size_t *behaviours, size_t *skipped, size_t *steps) {
  for (size_t bi = b0; bi < b1; bi++) {
    int brc = behavs[bi].is_init
        ? bfs_replay_init_one(behavs[bi].idx, bfs_keys, kw, use_pack, bfs_psucc,
                              on_reset, ctx, behaviours, skipped)
        : bfs_replay_edge_one(&bfs_edges[behavs[bi].idx], bfs_keys, kw, use_pack,
                              bfs_parent, bfs_psucc, bfs_pseq, bfs_psite, bfs_paid,
                              path_states_p, path_succs_p, path_seqs_p, path_sites_p, path_aids_p, path_cap_p,
                              on_reset, on_step, ctx, behaviours, skipped, steps);
    if (brc != TLAC_OK) return brc;
  }
  return TLAC_OK;
}

static int bfs_replay_parallel(size_t jobs, const bfs_behav_t *behavs, size_t n_behavs, uint64_t total_weight,
                               const uint32_t *bfs_keys, size_t kw, int use_pack,
                               const uint32_t *bfs_parent, const uint32_t *bfs_psucc,
                               const uint32_t *bfs_pseq, const int *bfs_psite, const int *bfs_paid,
                               const bfs_edge_t *bfs_edges,
                               uint32_t **path_states_p, uint32_t **path_succs_p,
                               uint32_t **path_seqs_p, int **path_sites_p, int **path_aids_p, size_t *path_cap_p,
                               tlac_bfs_reset_fn on_reset, tlac_bfs_step_fn on_step, void *ctx,
                               const tlac_bfs_opts *opts, uint64_t call, const char *sig,
                               tlac_bfs_stats *st) {
  if (jobs > n_behavs) jobs = n_behavs;
  size_t *starts = malloc(jobs * sizeof(size_t));
  size_t *ends = malloc(jobs * sizeof(size_t));
  pid_t *pids = calloc(jobs, sizeof(pid_t));
  int *out_rfd = malloc(jobs * sizeof(int));
  int *err_rfd = malloc(jobs * sizeof(int));
  int *res_rfd = malloc(jobs * sizeof(int));
  bfs_obuf_t *out_bufs = calloc(jobs, sizeof(bfs_obuf_t));
  bfs_obuf_t *err_bufs = calloc(jobs, sizeof(bfs_obuf_t));
  bfs_obuf_t *res_bufs = calloc(jobs, sizeof(bfs_obuf_t));
  bfs_wres_t *wres = calloc(jobs, sizeof(bfs_wres_t));
  uint8_t *res_ok = calloc(jobs, sizeof(uint8_t));
  uint8_t *killed = calloc(jobs, sizeof(uint8_t));
  struct pollfd *pfds = malloc(jobs * 3 * sizeof(struct pollfd));
  if (!starts || !ends || !pids || !out_rfd || !err_rfd || !res_rfd ||
      !out_bufs || !err_bufs || !res_bufs || !wres || !res_ok || !killed || !pfds) {
    perror("malloc");
    abort();
  }
  for (size_t w = 0; w < jobs; w++) {
    out_rfd[w] = -1;
    err_rfd[w] = -1;
    res_rfd[w] = -1;
  }

  bfs_compute_partition(behavs, n_behavs, total_weight, jobs, starts, ends);

  int use_reexec = !bfs_is_single_threaded();
  char **self_argv = use_reexec ? bfs_read_self_argv() : NULL;
  int rc = TLAC_OK;
  if (use_reexec && !self_argv) {
    rc = bfs_replay_range(behavs, 0, n_behavs, bfs_keys, kw, use_pack, bfs_parent, bfs_psucc, bfs_pseq, bfs_psite, bfs_paid,
                          bfs_edges, path_states_p, path_succs_p, path_seqs_p, path_sites_p, path_aids_p, path_cap_p,
                          on_reset, on_step, ctx, &st->behaviours, &st->skipped_behaviours, &st->steps);
    goto done;
  }

  fflush(stdout);
  fflush(stderr);

  pid_t parent_pid = getpid();
  (void)parent_pid;
  size_t forked = 0;
  int fork_err = 0;
  for (size_t w = 0; w < jobs; w++) {
    int op[2], ep[2], rp[2];
    if (pipe(op) != 0) { fork_err = 1; break; }
    if (pipe(ep) != 0) { close(op[0]); close(op[1]); fork_err = 1; break; }
    if (pipe(rp) != 0) { close(op[0]); close(op[1]); close(ep[0]); close(ep[1]); fork_err = 1; break; }
    fcntl(op[0], F_SETFD, FD_CLOEXEC);
    fcntl(ep[0], F_SETFD, FD_CLOEXEC);
    fcntl(rp[0], F_SETFD, FD_CLOEXEC);
    char **child_env = use_reexec ? bfs_build_child_env(w, jobs, rp[1], call, sig) : NULL;
    pid_t pid = fork();
    if (pid < 0) {
      bfs_free_child_env(child_env);
      close(op[0]); close(op[1]); close(ep[0]); close(ep[1]); close(rp[0]); close(rp[1]);
      fork_err = 1;
      break;
    }
    if (pid == 0) {
#ifdef __linux__
      bfs_arm_pdeathsig(parent_pid);
#endif
      for (size_t k = 0; k < forked; k++) {
        if (out_rfd[k] >= 0) close(out_rfd[k]);
        if (err_rfd[k] >= 0) close(err_rfd[k]);
        if (res_rfd[k] >= 0) close(res_rfd[k]);
      }
      close(op[0]);
      close(ep[0]);
      close(rp[0]);
      if (dup2(op[1], STDOUT_FILENO) < 0 || dup2(ep[1], STDERR_FILENO) < 0) _exit(126);
      close(op[1]);
      close(ep[1]);
      if (use_reexec) {
        execve("/proc/self/exe", self_argv + 1, child_env);
        _exit(127);
      }
      bfs_wres_t wr;
      memset(&wr, 0, sizeof(wr));
      wr.rc = bfs_replay_range(behavs, starts[w], ends[w], bfs_keys, kw, use_pack, bfs_parent, bfs_psucc,
                               bfs_pseq, bfs_psite, bfs_paid, bfs_edges, path_states_p, path_succs_p, path_seqs_p,
                               path_sites_p, path_aids_p, path_cap_p, on_reset, on_step, ctx,
                               &wr.behaviours, &wr.skipped_behaviours, &wr.steps);
      bfs_send_result(rp[1], &wr, opts, ctx);
      bfs_flush_llvm_profile();
      _exit(0);
    }
    bfs_free_child_env(child_env);
    close(op[1]);
    close(ep[1]);
    close(rp[1]);
    pids[w] = pid;
    out_rfd[w] = op[0];
    err_rfd[w] = ep[0];
    res_rfd[w] = rp[0];
    forked++;
  }
  bfs_free_self_argv(self_argv);

  if (fork_err) {
    for (size_t k = 0; k < forked; k++) {
      if (pids[k] > 0) kill(pids[k], SIGTERM);
      if (out_rfd[k] >= 0) close(out_rfd[k]);
      if (err_rfd[k] >= 0) close(err_rfd[k]);
      if (res_rfd[k] >= 0) close(res_rfd[k]);
    }
    for (size_t k = 0; k < forked; k++) {
      if (pids[k] > 0) {
        int ws;
        while (waitpid(pids[k], &ws, 0) < 0 && errno == EINTR) {}
      }
    }
    rc = TLAC_ERR_RUNTIME;
    goto done;
  }

  size_t first_fail = jobs;
  char rbuf[8192];
  for (;;) {
    nfds_t nf = 0;
    int *fds[3] = {out_rfd, err_rfd, res_rfd};
    bfs_obuf_t *bufs[3] = {out_bufs, err_bufs, res_bufs};
    for (size_t w = 0; w < jobs; w++)
      for (int k = 0; k < 3; k++)
        if (fds[k][w] >= 0) { pfds[nf].fd = fds[k][w]; pfds[nf].events = POLLIN; pfds[nf].revents = 0; nf++; }
    if (nf == 0) break;
    int pr = poll(pfds, nf, -1);
    if (pr < 0) {
      if (errno == EINTR) continue;
      break;
    }
    nfds_t pi = 0;
    for (size_t w = 0; w < jobs; w++) {
      for (int k = 0; k < 3; k++) {
        if (fds[k][w] < 0) continue;
        short rev = pfds[pi++].revents;
        if (!(rev & (POLLIN | POLLHUP | POLLERR))) continue;
        ssize_t n = read(fds[k][w], rbuf, sizeof(rbuf));
        if (n > 0) {
          bfs_obuf_append(&bufs[k][w], rbuf, (size_t)n);
          continue;
        }
        if (n < 0 && errno == EINTR) continue;
        close(fds[k][w]);
        fds[k][w] = -1;
        if (k != 2) continue;
        if (res_bufs[w].len >= sizeof(bfs_wres_t)) {
          memcpy(&wres[w], res_bufs[w].buf, sizeof(bfs_wres_t));
          res_ok[w] = res_bufs[w].len == sizeof(bfs_wres_t) + wres[w].payload;
        }
        if (!res_ok[w]) wres[w].rc = TLAC_ERR_RUNTIME;
        if ((wres[w].rc != TLAC_OK || !res_ok[w]) && !killed[w] && w < first_fail) {
          first_fail = w;
          for (size_t j = first_fail + 1; j < jobs; j++) {
            if (!killed[j] && pids[j] > 0) {
              killed[j] = 1;
              kill(pids[j], SIGTERM);
            }
          }
        }
      }
    }
  }

  for (size_t w = 0; w < jobs; w++) {
    int ws = 0;
    while (waitpid(pids[w], &ws, 0) < 0 && errno == EINTR) {}
    if (!killed[w] && (!res_ok[w] || !WIFEXITED(ws) || WEXITSTATUS(ws) != 0)) {
      if (wres[w].rc == TLAC_OK) wres[w].rc = TLAC_ERR_RUNTIME;
      if (w < first_fail) first_fail = w;
    }
  }

  size_t upto = first_fail < jobs ? first_fail + 1 : jobs;
  for (size_t w = 0; w < upto; w++) {
    if (out_bufs[w].len > 0) (void)fwrite(out_bufs[w].buf, 1, out_bufs[w].len, stdout);
    if (err_bufs[w].len > 0) (void)fwrite(err_bufs[w].buf, 1, err_bufs[w].len, stderr);
    fflush(stdout);
    fflush(stderr);
    st->behaviours += wres[w].behaviours;
    st->skipped_behaviours += wres[w].skipped_behaviours;
    st->steps += wres[w].steps;
    if (res_ok[w] && opts->merge && wres[w].payload &&
        opts->merge(ctx, res_bufs[w].buf + sizeof(bfs_wres_t), (size_t)wres[w].payload) != 0 &&
        wres[w].rc == TLAC_OK) {
      wres[w].rc = TLAC_ERR_RUNTIME;
      if (w < first_fail) first_fail = w;
      upto = w + 1;
    }
  }
  size_t lw = first_fail < jobs ? first_fail : jobs - 1;
  last_err.status = wres[lw].err_status;
  last_err.prop_idx = wres[lw].err_prop_idx;
  last_err.prop_name = err_prop_name(wres[lw].err_status, wres[lw].err_prop_idx);
  last_err.fail_code = wres[lw].err_code;
  rc = first_fail < jobs ? wres[first_fail].rc : TLAC_OK;

done:
  for (size_t w = 0; w < jobs; w++) {
    free(out_bufs[w].buf);
    free(err_bufs[w].buf);
    free(res_bufs[w].buf);
  }
  free(starts); free(ends); free(pids); free(out_rfd); free(err_rfd); free(res_rfd);
  free(out_bufs); free(err_bufs); free(res_bufs); free(wres); free(res_ok); free(killed); free(pfds);
  return rc;
}

int tlac_bfs_replay(const tlac_bfs_opts *opts, tlac_bfs_reset_fn on_reset,
                    tlac_bfs_step_fn on_step, void *ctx, tlac_bfs_stats *stats) {
  tlac_bfs_opts def_opts = {0, 0, 0, TLAC_BFS_MIN_EDGE_COVER, NULL, NULL};
  if (!opts) opts = &def_opts;
  uint64_t call = ++bfs_calls;
  tlac_bfs_stats st;
  memset(&st, 0, sizeof(st));
  st.status = TLAC_OK;

  if (!model_ready) {
    int rc = tlac_fuzz_init_model();
    if (rc != TLAC_OK) {
      st.status = rc;
      if (stats) *stats = st;
      return rc;
    }
  } else {
    ensure_thr();
  }
  if (init_n == 0) {
    st.status = TLAC_ERR_NO_INIT;
    if (stats) *stats = st;
    return TLAC_ERR_NO_INIT;
  }

  int use_pack = (all_typed && tl_spec.pack != NULL && tl_spec.unpack != NULL) ? 1 : 0;
  int rc = TLAC_OK;

retry_bfs:;
  size_t kw = use_pack ? (size_t)(tl_spec.nwords ? tl_spec.nwords : 1) : (size_t)ns_stride;
  size_t st_cap = 256;
  size_t n_states = 0;
  size_t ht_cap = 1024;
  size_t edge_cap = 512;
  size_t n_edges = 0;
  size_t path_cap = 64;

  uint32_t *bfs_keys = malloc(st_cap * kw * sizeof(uint32_t));
  uint32_t *bfs_ht = calloc(ht_cap, sizeof(uint32_t));
  uint32_t *bfs_parent = malloc(st_cap * sizeof(uint32_t));
  uint32_t *bfs_psucc = malloc(st_cap * sizeof(uint32_t));
  uint32_t *bfs_pseq = malloc(st_cap * sizeof(uint32_t));
  int *bfs_psite = malloc(st_cap * sizeof(int));
  int *bfs_paid = malloc(st_cap * sizeof(int));
  uint32_t *bfs_depth = malloc(st_cap * sizeof(uint32_t));
  uint8_t *bfs_has_out = calloc(st_cap, sizeof(uint8_t));
  bfs_edge_t *bfs_edges = malloc(edge_cap * sizeof(bfs_edge_t));
  uint32_t *path_states = malloc(path_cap * sizeof(uint32_t));
  uint32_t *path_succs = malloc(path_cap * sizeof(uint32_t));
  uint32_t *path_seqs = malloc(path_cap * sizeof(uint32_t));
  int *path_sites = malloc(path_cap * sizeof(int));
  int *path_aids = malloc(path_cap * sizeof(int));
  uint32_t *tmp_key = malloc(kw * sizeof(uint32_t));
  bfs_se_t *se_buf = NULL;
  uint32_t *se_wbuf = NULL;
  size_t se_cap = 0;

  if (!bfs_keys || !bfs_ht || !bfs_parent || !bfs_psucc || !bfs_pseq || !bfs_psite || !bfs_paid || !bfs_depth ||
      !bfs_has_out || !bfs_edges || !path_states || !path_succs || !path_seqs || !path_sites || !path_aids || !tmp_key) {
    perror("malloc");
    abort();
  }

  memset(&st, 0, sizeof(st));
  st.status = TLAC_OK;
  if (__builtin_expect(fuzz_stats_on, 0)) {
    tlac_fuzz_stats_reset();
  }
  in_bfs_replay = 1;

  for (size_t i = 0; i < init_n; i++) {
    const V *is = init_slots + i * (size_t)ns_stride;
    if (!bfs_encode_state(is, tmp_key, use_pack)) {
      if (use_pack) {
        free(bfs_keys); free(bfs_ht); free(bfs_parent); free(bfs_psucc); free(bfs_pseq);
        free(bfs_psite); free(bfs_paid); free(bfs_depth); free(bfs_has_out); free(bfs_edges);
        free(path_states); free(path_succs); free(path_seqs); free(path_sites); free(path_aids); free(tmp_key);
        free(se_buf); free(se_wbuf);
        use_pack = 0;
        goto retry_bfs;
      }
      rc = TLAC_ERR_RUNTIME;
      goto cleanup;
    }
    uint64_t h = bfs_hash_key(tmp_key, kw);
    if (bfs_ht_find(bfs_ht, ht_cap, bfs_keys, kw, tmp_key, h) != UINT32_MAX) continue;
    if (opts->max_states > 0 && n_states >= opts->max_states) {
      st.truncated = 1;
      break;
    }
    if (n_states == st_cap) {
      st_cap *= 2;
      bfs_keys = realloc(bfs_keys, st_cap * kw * sizeof(uint32_t));
      bfs_parent = realloc(bfs_parent, st_cap * sizeof(uint32_t));
      bfs_psucc = realloc(bfs_psucc, st_cap * sizeof(uint32_t));
      bfs_pseq = realloc(bfs_pseq, st_cap * sizeof(uint32_t));
      bfs_psite = realloc(bfs_psite, st_cap * sizeof(int));
      bfs_paid = realloc(bfs_paid, st_cap * sizeof(int));
      bfs_depth = realloc(bfs_depth, st_cap * sizeof(uint32_t));
      bfs_has_out = realloc(bfs_has_out, st_cap * sizeof(uint8_t));
      if (!bfs_keys || !bfs_parent || !bfs_psucc || !bfs_pseq || !bfs_psite || !bfs_paid || !bfs_depth || !bfs_has_out) {
        perror("realloc"); abort();
      }
      memset(bfs_has_out + n_states, 0, (st_cap - n_states) * sizeof(uint8_t));
    }
    if ((n_states + 1) * 10 >= ht_cap * 7) {
      bfs_ht = bfs_ht_grow(bfs_ht, &ht_cap, bfs_keys, kw, n_states);
    }
    uint32_t id = (uint32_t)n_states++;
    memcpy(bfs_keys + (size_t)id * kw, tmp_key, kw * sizeof(uint32_t));
    bfs_parent[id] = UINT32_MAX;
    bfs_psucc[id] = (uint32_t)i;
    bfs_pseq[id] = 0;
    bfs_psite[id] = 0;
    bfs_paid[id] = -1;
    bfs_depth[id] = 0;
    bfs_has_out[id] = 0;
    bfs_ht_insert(bfs_ht, ht_cap, bfs_keys, kw, id, h);
  }

  int hit_max_edges = 0;
  for (size_t q = 0; q < n_states; q++) {
    uint32_t d = bfs_depth[q];
    if (d > st.max_depth_reached) st.max_depth_reached = d;
    if (opts->max_depth > 0 && d >= opts->max_depth) {
      st.truncated = 1;
      break;
    }
    tl_transient_begin();
    cur_ta_end = 0;
    succ_ta_end = 0;
    step_ta_top = 0;
    succ_n = 0;
    bfs_decode_state(bfs_keys + q * kw, cur_slots, use_pack);
    rc = tlac_fuzz_enumerate_next();
    if (rc != TLAC_OK) goto cleanup;

    size_t se_n = 0;
    for (size_t k = 0; k < succ_n; k++) {
      if (opts->max_edges > 0 && n_edges >= opts->max_edges) {
        st.truncated = 1;
        hit_max_edges = 1;
        break;
      }
      const V *ss = succ_slots + succs[k].slot_off;
      if (!bfs_encode_state(ss, tmp_key, use_pack)) {
        if (use_pack) {
          free(bfs_keys); free(bfs_ht); free(bfs_parent); free(bfs_psucc); free(bfs_pseq);
          free(bfs_psite); free(bfs_paid); free(bfs_depth); free(bfs_has_out); free(bfs_edges);
          free(path_states); free(path_succs); free(path_seqs); free(path_sites); free(path_aids); free(tmp_key);
          free(se_buf); free(se_wbuf);
          use_pack = 0;
          goto retry_bfs;
        }
        rc = TLAC_ERR_RUNTIME;
        goto cleanup;
      }
      uint64_t h = bfs_hash_key(tmp_key, kw);
      if (__builtin_expect(fuzz_stats_on, 0)) {
        if (se_n == se_cap) {
          size_t nc = se_cap ? se_cap * 2 : 64;
          se_buf = realloc(se_buf, nc * sizeof(bfs_se_t));
          se_wbuf = realloc(se_wbuf, nc * kw * sizeof(uint32_t));
          if (!se_buf || !se_wbuf) { perror("realloc"); abort(); }
          se_cap = nc;
        }
        memcpy(se_wbuf + se_n * kw, tmp_key, kw * sizeof(uint32_t));
        se_buf[se_n].act_id = succs[k].act_id;
        se_buf[se_n].h = h;
        se_buf[se_n].w_off = se_n * kw;
        se_n++;
      }
      uint32_t vid = bfs_ht_find(bfs_ht, ht_cap, bfs_keys, kw, tmp_key, h);
      uint8_t is_tree = 0;
      if (vid == UINT32_MAX) {
        if (opts->max_states > 0 && n_states >= opts->max_states) {
          st.truncated = 1;
        } else {
          if (n_states == st_cap) {
            size_t old_cap = st_cap;
            st_cap *= 2;
            bfs_keys = realloc(bfs_keys, st_cap * kw * sizeof(uint32_t));
            bfs_parent = realloc(bfs_parent, st_cap * sizeof(uint32_t));
            bfs_psucc = realloc(bfs_psucc, st_cap * sizeof(uint32_t));
            bfs_pseq = realloc(bfs_pseq, st_cap * sizeof(uint32_t));
            bfs_psite = realloc(bfs_psite, st_cap * sizeof(int));
            bfs_paid = realloc(bfs_paid, st_cap * sizeof(int));
            bfs_depth = realloc(bfs_depth, st_cap * sizeof(uint32_t));
            bfs_has_out = realloc(bfs_has_out, st_cap * sizeof(uint8_t));
            if (!bfs_keys || !bfs_parent || !bfs_psucc || !bfs_pseq || !bfs_psite || !bfs_paid || !bfs_depth || !bfs_has_out) {
              perror("realloc"); abort();
            }
            memset(bfs_has_out + old_cap, 0, (st_cap - old_cap) * sizeof(uint8_t));
          }
          if ((n_states + 1) * 10 >= ht_cap * 7) {
            bfs_ht = bfs_ht_grow(bfs_ht, &ht_cap, bfs_keys, kw, n_states);
          }
          vid = (uint32_t)n_states++;
          memcpy(bfs_keys + (size_t)vid * kw, tmp_key, kw * sizeof(uint32_t));
          bfs_parent[vid] = (uint32_t)q;
          bfs_psucc[vid] = (uint32_t)k;
          bfs_pseq[vid] = succs[k].act_seq;
          bfs_psite[vid] = succs[k].act_site;
          bfs_paid[vid] = succs[k].act_id;
          bfs_depth[vid] = d + 1;
          bfs_has_out[vid] = 0;
          if (d + 1 > st.max_depth_reached) st.max_depth_reached = d + 1;
          bfs_ht_insert(bfs_ht, ht_cap, bfs_keys, kw, vid, h);
          is_tree = 1;
        }
      }
      if (n_edges == edge_cap) {
        edge_cap *= 2;
        bfs_edges = realloc(bfs_edges, edge_cap * sizeof(bfs_edge_t));
        if (!bfs_edges) { perror("realloc"); abort(); }
      }
      bfs_edges[n_edges].from = (uint32_t)q;
      bfs_edges[n_edges].to = vid;
      bfs_edges[n_edges].succ_idx = (uint32_t)k;
      bfs_edges[n_edges].act_seq = succs[k].act_seq;
      bfs_edges[n_edges].act_site = succs[k].act_site;
      bfs_edges[n_edges].act_id = succs[k].act_id;
      bfs_edges[n_edges].is_tree = is_tree;
      n_edges++;
      bfs_has_out[q] = 1;
    }
    if (__builtin_expect(fuzz_stats_on, 0)) {
      bfs_stats_commit(se_buf, se_wbuf, se_n, kw);
    }
    if (hit_max_edges) break;
  }
  if (__builtin_expect(fuzz_stats_on, 0)) {
    f_stats_complete = st.truncated ? 0 : 1;
  }

  st.states = n_states;
  st.edges = n_edges;

  if (on_reset || on_step) {
    int target = bfs_child && call == bfs_child_call;
    size_t shard_idx = bfs_child_idx, shard_tot = bfs_child_tot;
    int has_shard = target || bfs_parse_shard(&shard_idx, &shard_tot);
    size_t jobs = (has_shard || bfs_child) ? 1 : bfs_parse_jobs();
    if (jobs > 1 && !(opts->save && opts->merge)) jobs = 1;
    if (has_shard || jobs > 1) {
      size_t bcap = n_edges + 64;
      size_t n_behavs = 0;
      uint64_t total_weight = 0;
      bfs_behav_t *behavs = malloc(bcap * sizeof(bfs_behav_t));
      if (!behavs) { perror("malloc"); abort(); }
      for (size_t i = 0; i < n_states; i++) {
        if (bfs_parent[i] != UINT32_MAX || bfs_has_out[i]) continue;
        if (n_behavs == bcap) {
          bcap *= 2;
          behavs = realloc(behavs, bcap * sizeof(bfs_behav_t));
          if (!behavs) { perror("realloc"); abort(); }
        }
        behavs[n_behavs].is_init = 1;
        behavs[n_behavs].idx = (uint32_t)i;
        behavs[n_behavs].weight = 1;
        total_weight += 1;
        n_behavs++;
      }
      for (size_t ei = 0; ei < n_edges; ei++) {
        const bfs_edge_t *e = &bfs_edges[ei];
        if (!opts->cover_all_edges && e->is_tree && e->to != UINT32_MAX && bfs_has_out[e->to]) continue;
        if (n_behavs == bcap) {
          bcap *= 2;
          behavs = realloc(behavs, bcap * sizeof(bfs_behav_t));
          if (!behavs) { perror("realloc"); abort(); }
        }
        uint32_t wt = bfs_depth[e->from] + 2u;
        behavs[n_behavs].is_init = 0;
        behavs[n_behavs].idx = (uint32_t)ei;
        behavs[n_behavs].weight = wt;
        total_weight += wt;
        n_behavs++;
      }
      char sig[192];
      bfs_call_sig(sig, sizeof(sig), opts, n_states, n_behavs, (on_reset ? 1 : 0) | (on_step ? 2 : 0));
      if (has_shard) {
        size_t eff_tot = shard_tot > n_behavs ? n_behavs : shard_tot;
        bfs_wres_t wr;
        memset(&wr, 0, sizeof(wr));
        wr.rc = TLAC_OK;
        if (target) {
          fflush(stdout);
          fflush(stderr);
          dup2(bfs_child_out, STDOUT_FILENO);
          dup2(bfs_child_err, STDERR_FILENO);
        }
        if (target && strcmp(sig, bfs_child_sig) != 0) {
          fprintf(stderr, "tlac_bfs_replay: re-executed worker reached call %llu as %s, parent %s\n",
                  (unsigned long long)call, sig, bfs_child_sig);
          wr.rc = TLAC_ERR_RUNTIME;
        } else if (eff_tot > 0 && shard_idx < eff_tot) {
          size_t *starts = malloc(eff_tot * sizeof(size_t));
          size_t *ends = malloc(eff_tot * sizeof(size_t));
          if (!starts || !ends) { perror("malloc"); abort(); }
          bfs_compute_partition(behavs, n_behavs, total_weight, eff_tot, starts, ends);
          for (size_t bi = starts[shard_idx]; bi < ends[shard_idx]; bi++) {
            int brc = behavs[bi].is_init
                ? bfs_replay_init_one(behavs[bi].idx, bfs_keys, kw, use_pack, bfs_psucc,
                                      on_reset, ctx, &wr.behaviours, &wr.skipped_behaviours)
                : bfs_replay_edge_one(&bfs_edges[behavs[bi].idx], bfs_keys, kw, use_pack,
                                      bfs_parent, bfs_psucc, bfs_pseq, bfs_psite, bfs_paid,
                                      &path_states, &path_succs, &path_seqs, &path_sites, &path_aids, &path_cap,
                                      on_reset, on_step, ctx, &wr.behaviours, &wr.skipped_behaviours, &wr.steps);
            if (brc != TLAC_OK) {
              wr.rc = brc;
              break;
            }
          }
          free(starts);
          free(ends);
        }
        if (target) {
          bfs_send_result(bfs_child_fd, &wr, opts, ctx);
          bfs_flush_llvm_profile();
          _exit(0);
        }
        st.behaviours = wr.behaviours;
        st.skipped_behaviours = wr.skipped_behaviours;
        st.steps = wr.steps;
        rc = wr.rc;
        free(behavs);
        goto cleanup;
      }
      if (n_behavs > 1) {
        rc = bfs_replay_parallel(jobs, behavs, n_behavs, total_weight,
                                 bfs_keys, kw, use_pack, bfs_parent, bfs_psucc, bfs_pseq, bfs_psite, bfs_paid,
                                 bfs_edges, &path_states, &path_succs, &path_seqs, &path_sites, &path_aids, &path_cap,
                                 on_reset, on_step, ctx, opts, call, sig, &st);
        free(behavs);
        goto cleanup;
      }
      free(behavs);
    }

    for (size_t i = 0; i < n_states; i++) {
      if (bfs_parent[i] != UINT32_MAX) continue;
      if (bfs_has_out[i]) continue;
      int brc = bfs_replay_init_one(i, bfs_keys, kw, use_pack, bfs_psucc,
                                    on_reset, ctx, &st.behaviours, &st.skipped_behaviours);
      if (brc != TLAC_OK) {
        rc = brc;
        goto cleanup;
      }
    }

    for (size_t ei = 0; ei < n_edges; ei++) {
      const bfs_edge_t *e = &bfs_edges[ei];
      if (!opts->cover_all_edges && e->is_tree && e->to != UINT32_MAX && bfs_has_out[e->to]) {
        continue;
      }
      int brc = bfs_replay_edge_one(e, bfs_keys, kw, use_pack,
                                    bfs_parent, bfs_psucc, bfs_pseq, bfs_psite, bfs_paid,
                                    &path_states, &path_succs, &path_seqs, &path_sites, &path_aids, &path_cap,
                                    on_reset, on_step, ctx, &st.behaviours, &st.skipped_behaviours, &st.steps);
      if (brc != TLAC_OK) {
        rc = brc;
        goto cleanup;
      }
    }
  }

cleanup:
  in_bfs_replay = 0;
  free(bfs_keys);
  free(bfs_ht);
  free(bfs_parent);
  free(bfs_psucc);
  free(bfs_pseq);
  free(bfs_psite);
  free(bfs_paid);
  free(bfs_depth);
  free(bfs_has_out);
  free(bfs_edges);
  free(path_states);
  free(path_succs);
  free(path_seqs);
  free(path_sites);
  free(path_aids);
  free(tmp_key);
  free(se_buf);
  free(se_wbuf);
  st.status = rc;
  if (stats) *stats = st;
  return rc;
}

int tlac_fuzz_nactions(void) { return tl_spec.nactops; }

const char *tlac_fuzz_action_name(int act_idx) {
  if (act_idx < 0 || act_idx >= tl_spec.nactops || !tl_spec.actopnames) return NULL;
  return tl_spec.actopnames[act_idx];
}

void tlac_fuzz_stats_enable(int enable) {
  fuzz_stats_on = enable ? 1 : 0;
  if (fuzz_stats_on) {
    ensure_thr();
    fuzz_stats_ensure();
  }
}

void tlac_fuzz_stats_reset(void) {
  ensure_thr();
  if (f_stats) {
    int na = tl_spec.nactops > 0 ? tl_spec.nactops : 1;
    memset(f_stats, 0, (size_t)na * sizeof(tlac_act_stat));
  }
  f_stats_expanded = 0;
  f_stats_max_out = 0;
  f_stats_complete = 0;
}

int tlac_fuzz_stats_get(int act_idx, tlac_act_stat *out) {
  if (!out || act_idx < 0 || act_idx >= tl_spec.nactops) return 0;
  if (!f_stats) {
    memset(out, 0, sizeof(*out));
    return 1;
  }
  *out = f_stats[act_idx];
  return 1;
}

void tlac_fuzz_stats_report(FILE *f) {
  if (!f) f = stdout;
  int na = tl_spec.nactops;
  if (na <= 0 || !f_stats) return;
  uint64_t tot_edges = 0, tot_pairs = 0, tot_nondet = 0, gmaxb = 0;
  int ndead = 0;
  for (int a = 0; a < na; a++) {
    tot_edges += f_stats[a].edges;
    tot_pairs += f_stats[a].pairs;
    tot_nondet += f_stats[a].nondet_pairs;
    if (f_stats[a].max_branch > gmaxb) gmaxb = f_stats[a].max_branch;
    if (f_stats[a].hits == 0) ndead++;
  }
  uint64_t tot_det = tot_pairs - tot_nondet;
  double det_pct = tot_pairs ? 100.0 * (double)tot_det / (double)tot_pairs : 100.0;
  fprintf(f, "Action coverage & permissiveness (%d actions, %llu states expanded, %llu edges, %llu pairs, %llu det_pairs, %.1f%% det, max_branch=%llu, max_out=%llu):\n",
          na, (unsigned long long)f_stats_expanded, (unsigned long long)tot_edges,
          (unsigned long long)tot_pairs, (unsigned long long)tot_det, det_pct,
          (unsigned long long)gmaxb, (unsigned long long)f_stats_max_out);
  for (int a = 0; a < na; a++) {
    const char *nm = (tl_spec.actopnames && tl_spec.actopnames[a]) ? tl_spec.actopnames[a] : "?";
    uint64_t dp = f_stats[a].pairs - f_stats[a].nondet_pairs;
    double pct = f_stats[a].pairs ? 100.0 * (double)dp / (double)f_stats[a].pairs : 100.0;
    fprintf(f, "  action %s: hits=%llu edges=%llu pairs=%llu nondet=%llu max_branch=%llu det=%.1f%%\n",
            nm, (unsigned long long)f_stats[a].hits, (unsigned long long)f_stats[a].edges,
            (unsigned long long)f_stats[a].pairs, (unsigned long long)f_stats[a].nondet_pairs,
            (unsigned long long)f_stats[a].max_branch, pct);
  }
  if (ndead == 0) {
    fprintf(f, "Dead actions (0): none\n");
  } else {
    fprintf(f, "Dead actions (%d):", ndead);
    for (int a = 0; a < na; a++) {
      if (f_stats[a].hits == 0) fprintf(f, " %s", (tl_spec.actopnames && tl_spec.actopnames[a]) ? tl_spec.actopnames[a] : "?");
    }
    fprintf(f, "\n");
    if (f_stats_complete) {
      for (int a = 0; a < na; a++) {
        if (f_stats[a].hits == 0) {
          fprintf(f, "Warning: dead action %s (0 hits)\n",
                  (tl_spec.actopnames && tl_spec.actopnames[a]) ? tl_spec.actopnames[a] : "?");
        }
      }
    }
  }
}
