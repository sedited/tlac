#define _GNU_SOURCE
#include "tlac.h"
#include <inttypes.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

const tl_model tl_spec = {0};
const char *const tl_msgs[TL_MSG_COUNT] = { [0 ... TL_MSG_COUNT - 1] = "" };

static jmp_buf fail_jb;
static volatile int fail_caught;

static void catch_fail(int code) {
  fail_caught = code ? code : 1;
  longjmp(fail_jb, 1);
}

static uint64_t fp_poly, fp_tab[256];

static void fp_init(uint64_t poly) {
  fp_poly = poly;
  uint64_t pm[72], x = 1ull << 63;
  for (int i = 0; i < 72; i++) {
    pm[i] = x;
    x = (x >> 1) ^ ((x & 1ull) ? poly : 0ull);
  }
  for (int i = 0; i < 256; i++) {
    uint64_t v = 0;
    for (int j = 0; j < 8; j++) {
      if ((i >> j) & 1) v ^= pm[71 - j];
    }
    fp_tab[i] = v;
  }
}

static inline uint64_t fp_ext_b(uint64_t fp, uint8_t b) {
  return (fp >> 8) ^ fp_tab[(b ^ (uint8_t)fp) & 0xffu];
}

static inline uint64_t fp_ext_i(uint64_t fp, int32_t x) {
  uint32_t u = (uint32_t)x;
  fp = fp_ext_b(fp, (uint8_t)(u & 0xffu)); u >>= 8;
  fp = fp_ext_b(fp, (uint8_t)(u & 0xffu)); u >>= 8;
  fp = fp_ext_b(fp, (uint8_t)(u & 0xffu)); u >>= 8;
  fp = fp_ext_b(fp, (uint8_t)(u & 0xffu));
  return fp;
}

static inline uint64_t fp_ext_s(uint64_t fp, const char *s, size_t n) {
  for (size_t i = 0; i < n; i++) fp = fp_ext_b(fp, (uint8_t)s[i]);
  return fp;
}

static int n_strs, n_mvs;
static char **str_names;
static size_t *str_lens;
static V *str_vs;
static int32_t *mv_toks;
static char **mv_names;
static V *mv_vs;

static uint64_t fp_val(uint64_t fp, V v) {
  uint32_t k = VK(v);
  if (k == K_LAZY) {
    v = set_force(v);
    k = VK(v);
  }
  switch (k) {
  case K_BOOL:
    fp = fp_ext_b(fp, 0);
    return fp_ext_b(fp, v == VTRUE ? 't' : 'f');
  case K_INT:
    fp = fp_ext_b(fp, 1);
    return fp_ext_i(fp, (int32_t)int_of(v));
  case K_STR: {
    uint32_t r = v & VIDX;
    fp = fp_ext_b(fp, 3);
    fp = fp_ext_i(fp, (int32_t)str_lens[r]);
    return fp_ext_s(fp, str_names[r], str_lens[r]);
  }
  case K_MV: {
    uint32_t r = v & VIDX;
    fp = fp_ext_b(fp, 21);
    return fp_ext_i(fp, mv_toks[r]);
  }
  case K_SET: {
    uint32_t n = VN(v);
    uint32_t *d = VD(v);
    fp = fp_ext_b(fp, 5);
    fp = fp_ext_i(fp, (int32_t)n);
    for (uint32_t i = 0; i < n; i++) fp = fp_val(fp, d[i]);
    return fp;
  }
  case K_FCN: {
    uint32_t n = VN(v);
    uint32_t *ks = tl_fkeys(v);
    uint32_t *vs = tl_fvals(v);
    fp = fp_ext_b(fp, 9);
    fp = fp_ext_i(fp, (int32_t)n);
    for (uint32_t i = 0; i < n; i++) {
      fp = fp_val(fp, ks[i]);
      fp = fp_val(fp, vs[i]);
    }
    return fp;
  }
  default:
    fprintf(stderr, "unexpected kind %u\n", k);
    exit(2);
  }
}

static uint64_t fp_of(V v) { return fp_val(fp_poly, v); }

static int safe_vcmp(V a, V b, int *out) {
  size_t mk = tmp_mark();
  fail_caught = 0;
  tl_nested_hook = catch_fail;
  if (setjmp(fail_jb) == 0) {
    int c = vcmp(a, b);
    tl_nested_hook = NULL;
    *out = c < 0 ? -1 : c > 0 ? 1 : 0;
    return 1;
  }
  tl_nested_hook = NULL;
  tmp_release(mk);
  return 0;
}

static int safe_veq(V a, V b, int *out) {
  size_t mk = tmp_mark();
  fail_caught = 0;
  tl_nested_hook = catch_fail;
  if (setjmp(fail_jb) == 0) {
    int e = veq(a, b);
    tl_nested_hook = NULL;
    *out = e ? 1 : 0;
    return 1;
  }
  tl_nested_hook = NULL;
  tmp_release(mk);
  return 0;
}

static char *print_to_str(V v) {
  char *s = NULL;
  size_t n = 0;
  FILE *f = open_memstream(&s, &n);
  if (!f) { perror("open_memstream"); exit(2); }
  tl_print(f, v);
  fclose(f);
  return s;
}

static int pred_fp(uint64_t fp, uint64_t mask) {
  return (((fp ^ mask) >> 3) & 3ull) == 0ull;
}

static uint64_t mix_hash(uint64_t h, uint64_t x) {
  h ^= x + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2);
  return h;
}

typedef struct {
  char tag;
  int len;
  int64_t ival;
  int *a;
  int *b;
  uint64_t tlc_fp;
} node_t;

static V build_node(const node_t *nd, const V *arr, int use_rec_v) {
  switch (nd->tag) {
  case 'B': return v_bool((int)nd->ival);
  case 'I': return v_int(nd->ival);
  case 'S': return str_vs[nd->ival];
  case 'M': return mv_vs[nd->ival];
  case 'E': {
    V *e = nd->len ? malloc((size_t)nd->len * sizeof(V)) : NULL;
    for (int i = 0; i < nd->len; i++) e[i] = arr[nd->a[i]];
    V r = mk_set(e, (size_t)nd->len);
    free(e);
    return r;
  }
  case 'T': {
    V *e = nd->len ? malloc((size_t)nd->len * sizeof(V)) : NULL;
    for (int i = 0; i < nd->len; i++) e[i] = arr[nd->a[i]];
    V r = mk_seq(e, (size_t)nd->len);
    free(e);
    return r;
  }
  case 'R': {
    V *k = malloc((size_t)nd->len * sizeof(V));
    V *v = malloc((size_t)nd->len * sizeof(V));
    for (int i = 0; i < nd->len; i++) {
      k[i] = str_vs[nd->a[i]];
      v[i] = arr[nd->b[i]];
    }
    V r;
    if (use_rec_v) {
      for (int i = 1; i < nd->len; i++) {
        V tk = k[i], tv = v[i];
        int j = i;
        while (j > 0 && vcmp(k[j - 1], tk) > 0) {
          k[j] = k[j - 1];
          v[j] = v[j - 1];
          j--;
        }
        k[j] = tk;
        v[j] = tv;
      }
      V sh = mk_rec_shape(k, (size_t)nd->len);
      r = mk_rec_v(sh, v, (size_t)nd->len);
    } else {
      r = mk_fcn(k, v, (size_t)nd->len);
    }
    free(k);
    free(v);
    return r;
  }
  case 'F': {
    V *k = nd->len ? malloc((size_t)nd->len * sizeof(V)) : NULL;
    V *v = nd->len ? malloc((size_t)nd->len * sizeof(V)) : NULL;
    for (int i = 0; i < nd->len; i++) {
      k[i] = arr[nd->a[i]];
      v[i] = arr[nd->b[i]];
    }
    V r = mk_fcn(k, v, (size_t)nd->len);
    free(k);
    free(v);
    return r;
  }
  case 'U': return set_subset(arr[nd->a[0]]);
  default:
    fprintf(stderr, "bad tag %c\n", nd->tag);
    exit(2);
  }
}

static int hex_val(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return 0;
}

static char *decode_hex(const char *h, size_t *out_len) {
  if (strcmp(h, "-") == 0) {
    char *s = calloc(1, 1);
    *out_len = 0;
    return s;
  }
  size_t hl = strlen(h), n = hl / 2;
  char *s = malloc(n + 1);
  for (size_t i = 0; i < n; i++) s[i] = (char)((hex_val(h[2 * i]) << 4) | hex_val(h[2 * i + 1]));
  s[n] = 0;
  *out_len = n;
  return s;
}

static void expect_hdr(FILE *f, const char *want) {
  char buf[32];
  if (fscanf(f, "%31s", buf) != 1 || strcmp(buf, want) != 0) {
    fprintf(stderr, "expected header %s, got %s\n", want, buf);
    exit(2);
  }
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: %s <cases.txt>\n", argv[0]);
    return 2;
  }
  FILE *f = fopen(argv[1], "r");
  if (!f) { perror(argv[1]); return 2; }

  tl_rt_init();

  uint64_t poly;
  expect_hdr(f, "P");
  if (fscanf(f, "%" SCNx64, &poly) != 1) return 2;
  fp_init(poly);

  expect_hdr(f, "S");
  if (fscanf(f, "%d", &n_strs) != 1) return 2;
  str_names = calloc((size_t)n_strs, sizeof(char *));
  str_lens = calloc((size_t)n_strs, sizeof(size_t));
  str_vs = calloc((size_t)n_strs, sizeof(V));
  for (int i = 0; i < n_strs; i++) {
    int32_t tok;
    char hex[1024];
    if (fscanf(f, "%" SCNd32 " %1023s", &tok, hex) != 2) return 2;
    (void)tok;
    str_names[i] = decode_hex(hex, &str_lens[i]);
    str_vs[i] = v_str((uint32_t)i, str_names[i]);
    if (str_lens[i] == 1 && (unsigned char)str_names[i][0] < 128) {
      tl_chr[(unsigned char)str_names[i][0]] = str_vs[i];
    }
  }

  expect_hdr(f, "M");
  if (fscanf(f, "%d", &n_mvs) != 1) return 2;
  mv_toks = calloc((size_t)n_mvs, sizeof(int32_t));
  mv_names = calloc((size_t)n_mvs, sizeof(char *));
  mv_vs = calloc((size_t)n_mvs, sizeof(V));
  for (int i = 0; i < n_mvs; i++) {
    char nm[128];
    if (fscanf(f, "%" SCNd32 " %127s", &mv_toks[i], nm) != 2) return 2;
    mv_names[i] = strdup(nm);
    mv_vs[i] = v_mv((uint32_t)i, mv_names[i]);
  }

  int n_vals;
  expect_hdr(f, "V");
  if (fscanf(f, "%d", &n_vals) != 1) return 2;
  node_t *nodes = calloc((size_t)n_vals, sizeof(node_t));
  for (int i = 0; i < n_vals; i++) {
    char tag[8];
    if (fscanf(f, "%7s", tag) != 1) return 2;
    nodes[i].tag = tag[0];
    switch (tag[0]) {
    case 'B': case 'I': case 'S': case 'M':
      if (fscanf(f, "%" SCNd64, &nodes[i].ival) != 1) return 2;
      break;
    case 'E': case 'T':
      if (fscanf(f, "%d", &nodes[i].len) != 1) return 2;
      nodes[i].a = nodes[i].len ? malloc((size_t)nodes[i].len * sizeof(int)) : NULL;
      for (int j = 0; j < nodes[i].len; j++) if (fscanf(f, "%d", &nodes[i].a[j]) != 1) return 2;
      break;
    case 'R': case 'F':
      if (fscanf(f, "%d", &nodes[i].len) != 1) return 2;
      nodes[i].a = nodes[i].len ? malloc((size_t)nodes[i].len * sizeof(int)) : NULL;
      nodes[i].b = nodes[i].len ? malloc((size_t)nodes[i].len * sizeof(int)) : NULL;
      for (int j = 0; j < nodes[i].len; j++) if (fscanf(f, "%d %d", &nodes[i].a[j], &nodes[i].b[j]) != 2) return 2;
      break;
    case 'U':
      nodes[i].len = 1;
      nodes[i].a = malloc(sizeof(int));
      if (fscanf(f, "%d", &nodes[i].a[0]) != 1) return 2;
      break;
    default:
      fprintf(stderr, "unknown value tag %s\n", tag);
      return 2;
    }
    if (fscanf(f, "%" SCNx64, &nodes[i].tlc_fp) != 1) return 2;
  }

  V *vals_p = calloc((size_t)n_vals, sizeof(V));
  V *vals_t = calloc((size_t)n_vals, sizeof(V));
  V *vals_p2 = calloc((size_t)n_vals, sizeof(V));

  uint64_t fp_checks = 0, cmp_checks = 0, strfcn_diffs = 0, swo_triples = 0;
  uint64_t set_checks = 0, sub_checks = 0, sub_elems = 0, cho_checks = 0, perm_checks = 0;
  uint64_t failures = 0;

  for (int i = 0; i < n_vals; i++) {
    vals_p[i] = build_node(&nodes[i], vals_p, 1);
    vals_p2[i] = build_node(&nodes[i], vals_p2, 0);
    if (vals_p[i] != vals_p2[i]) {
      fprintf(stderr, "FAIL build_node mk_rec_v vs mk_fcn mismatch at val %d\n", i);
      failures++;
    }
    uint64_t cf = fp_of(vals_p[i]);
    fp_checks++;
    if (cf != nodes[i].tlc_fp) {
      char *s = print_to_str(vals_p[i]);
      fprintf(stderr, "FAIL FP64 val %d (%s): tlc=%016" PRIx64 " c=%016" PRIx64 "\n", i, s, nodes[i].tlc_fp, cf);
      free(s);
      failures++;
    }
  }

  tl_transient_begin();
  for (int i = 0; i < n_vals; i++) {
    vals_t[i] = build_node(&nodes[i], vals_t, (i & 1));
    uint64_t cf = fp_of(vals_t[i]);
    fp_checks++;
    if (cf != nodes[i].tlc_fp) {
      fprintf(stderr, "FAIL transient FP64 val %d: tlc=%016" PRIx64 " c=%016" PRIx64 "\n", i, nodes[i].tlc_fp, cf);
      failures++;
    }
  }

  for (int i = 0; i < n_vals; i++) {
    int c1 = 99, c2 = 99, e1 = 99, e2 = 99;
    if (!safe_vcmp(vals_p[i], vals_p[i], &c1) || c1 != 0) {
      fprintf(stderr, "FAIL reflexivity persistent val %d\n", i);
      failures++;
    }
    if (!safe_vcmp(vals_t[i], vals_t[i], &c2) || c2 != 0) {
      fprintf(stderr, "FAIL reflexivity transient val %d\n", i);
      failures++;
    }
    if (!safe_vcmp(vals_p[i], vals_t[i], &c1) || c1 != 0) {
      fprintf(stderr, "FAIL persistent vs transient self-cmp val %d\n", i);
      failures++;
    }
    if (!safe_veq(vals_p[i], vals_t[i], &e1) || e1 != 1) {
      fprintf(stderr, "FAIL persistent vs transient self-eq val %d\n", i);
      failures++;
    }
    if (!safe_veq(vals_t[i], vals_p[i], &e2) || e2 != 1) {
      fprintf(stderr, "FAIL transient vs persistent self-eq val %d\n", i);
      failures++;
    }
  }

  int n_cmp;
  expect_hdr(f, "CMP");
  if (fscanf(f, "%d", &n_cmp) != 1) return 2;
  for (int t = 0; t < n_cmp; t++) {
    int i, j, tc, te, tcc, tce, sf;
    if (fscanf(f, "%d %d %d %d %d %d %d", &i, &j, &tc, &te, &tcc, &tce, &sf) != 7) return 2;
    int cc_p = 2, cc_t = 2, cc_pt = 2, cc_tp = 2;
    int ce_p = 2, ce_t = 2;
    if (!safe_vcmp(vals_p[i], vals_p[j], &cc_p)) cc_p = 2;
    if (!safe_vcmp(vals_t[i], vals_t[j], &cc_t)) cc_t = 2;
    if (!safe_vcmp(vals_p[i], vals_t[j], &cc_pt)) cc_pt = 2;
    if (!safe_vcmp(vals_t[i], vals_p[j], &cc_tp)) cc_tp = 2;
    if (!safe_veq(vals_p[i], vals_p[j], &ce_p)) ce_p = 2;
    if (!safe_veq(vals_t[i], vals_t[j], &ce_t)) ce_t = 2;
    cmp_checks++;

    if (cc_p != cc_t || cc_p != cc_pt || cc_p != cc_tp) {
      fprintf(stderr, "FAIL persist/transient vcmp drift (%d,%d): p=%d t=%d pt=%d tp=%d\n", i, j, cc_p, cc_t, cc_pt, cc_tp);
      failures++;
    }
    if (ce_p != ce_t) {
      fprintf(stderr, "FAIL persist/transient veq drift (%d,%d): p=%d t=%d\n", i, j, ce_p, ce_t);
      failures++;
    }
    if (cc_p != tc) {
      if ((sf & 3) && cc_p == tcc) {
        strfcn_diffs++;
      } else if ((sf & 4) && cc_p != 0 && cc_p != 2 && tcc != 0 && tcc != 2 && cc_p == -tcc) {
        strfcn_diffs++;
      } else {
        if (failures < 30) {
          char *sa = print_to_str(vals_p[i]), *sb = print_to_str(vals_p[j]);
          fprintf(stderr, "FAIL vcmp(%d [%c], %d [%c]) tlc=%d canon=%d c=%d sf=%d | a=%s | b=%s\n",
                  i, nodes[i].tag, j, nodes[j].tag, tc, tcc, cc_p, sf, sa, sb);
          free(sa); free(sb);
        }
        failures++;
      }
    }
    if (ce_p != te) {
      if ((sf & 3) && ce_p == tce) {
        strfcn_diffs++;
      } else {
        if (failures < 30) {
          char *sa = print_to_str(vals_p[i]), *sb = print_to_str(vals_p[j]);
          fprintf(stderr, "FAIL veq(%d [%c], %d [%c]) tlc=%d canon=%d c=%d sf=%d | a=%s | b=%s\n",
                  i, nodes[i].tag, j, nodes[j].tag, te, tce, ce_p, sf, sa, sb);
          free(sa); free(sb);
        }
        failures++;
      }
    }
    if (cc_p != 2 && ce_p != 2 && ((cc_p == 0) != (ce_p == 1))) {
      fprintf(stderr, "FAIL vcmp/veq inconsistency (%d,%d): vcmp=%d veq=%d\n", i, j, cc_p, ce_p);
      failures++;
    }
  }

  int swo_n = n_vals < 160 ? n_vals : 160;
  int8_t *cmat = malloc((size_t)swo_n * (size_t)swo_n);
  for (int i = 0; i < swo_n; i++) {
    for (int j = 0; j < swo_n; j++) {
      int c = 2;
      if (!safe_vcmp(vals_p[i], vals_p[j], &c)) c = 2;
      cmat[(size_t)i * swo_n + j] = (int8_t)c;
    }
  }
  for (int i = 0; i < swo_n; i++) {
    for (int j = 0; j < swo_n; j++) {
      int ab = cmat[(size_t)i * swo_n + j];
      int ba = cmat[(size_t)j * swo_n + i];
      if (ab != 2 && ba != 2 && ab != -ba) {
        char *sa = print_to_str(vals_p[i]), *sb = print_to_str(vals_p[j]);
        fprintf(stderr, "FAIL antisymmetry (%d,%d): ab=%d ba=%d | a=%s | b=%s\n", i, j, ab, ba, sa, sb);
        free(sa); free(sb);
        failures++;
      }
      if (ab == 2 || ba == 2) continue;
      for (int k = 0; k < swo_n; k++) {
        int bc = cmat[(size_t)j * swo_n + k];
        int cb = cmat[(size_t)k * swo_n + j];
        int ac = cmat[(size_t)i * swo_n + k];
        int ca = cmat[(size_t)k * swo_n + i];
        if (bc == 2 || cb == 2 || ac == 2 || ca == 2) continue;
        swo_triples++;
        if (ab <= 0 && bc <= 0 && ac > 0) {
          fprintf(stderr, "FAIL transitivity (%d,%d,%d): ab=%d bc=%d ac=%d\n", i, j, k, ab, bc, ac);
          failures++;
        }
        if (((ab < 0 && bc <= 0) || (ab <= 0 && bc < 0)) && ac >= 0) {
          fprintf(stderr, "FAIL strict transitivity (%d,%d,%d): ab=%d bc=%d ac=%d\n", i, j, k, ab, bc, ac);
          failures++;
        }
        if (ab == 0 && ac != bc) {
          fprintf(stderr, "FAIL eq-subst (%d,%d,%d): ab=%d bc=%d ac=%d\n", i, j, k, ab, bc, ac);
          failures++;
        }
      }
    }
  }
  free(cmat);

  tl_transient = 0;

  int n_sets;
  expect_hdr(f, "SET");
  if (fscanf(f, "%d", &n_sets) != 1) return 2;
  for (int t = 0; t < n_sets; t++) {
    int sid, nk;
    if (fscanf(f, "%d %d", &sid, &nk) != 2) return 2;
    uint64_t *efps = nk ? malloc((size_t)nk * sizeof(uint64_t)) : NULL;
    for (int j = 0; j < nk; j++) if (fscanf(f, "%" SCNx64, &efps[j]) != 1) return 2;
    V s = vals_p[sid];
    set_checks++;
    if (VK(s) != K_SET || (int)VN(s) != nk) {
      fprintf(stderr, "FAIL SET %d card: tlc=%d c=%u\n", sid, nk, VN(s));
      failures++;
    } else {
      for (int j = 0; j < nk; j++) {
        V ej = VD(s)[j];
        uint64_t cf = fp_of(ej);
        if (cf != efps[j]) {
          fprintf(stderr, "FAIL SET %d elem %d: tlc=%016" PRIx64 " c=%016" PRIx64 "\n", sid, j, efps[j], cf);
          failures++;
          break;
        }
        if (j > 0 && vcmp(VD(s)[j - 1], ej) >= 0) {
          fprintf(stderr, "FAIL SET %d not strictly ascending at %d\n", sid, j);
          failures++;
          break;
        }
      }
      V s_add = VEMPTY_SET;
      for (int j = nodes[sid].len - 1; j >= 0; j--) s_add = set_add(s_add, vals_p[nodes[sid].a[j]]);
      if (s_add != s) {
        fprintf(stderr, "FAIL SET %d set_add canonical ID mismatch\n", sid);
        failures++;
      }
      int mid = nodes[sid].len / 2;
      V *h1 = mid ? malloc((size_t)mid * sizeof(V)) : NULL;
      V *h2 = (nodes[sid].len - mid) ? malloc((size_t)(nodes[sid].len - mid) * sizeof(V)) : NULL;
      for (int j = 0; j < mid; j++) h1[j] = vals_p[nodes[sid].a[j]];
      for (int j = mid; j < nodes[sid].len; j++) h2[j - mid] = vals_p[nodes[sid].a[j]];
      V s_u = set_union(mk_set(h1, (size_t)mid), mk_set(h2, (size_t)(nodes[sid].len - mid)));
      V s_i = set_inter(s, mk_set(h1, (size_t)mid));
      V s_d = set_diff(s, s_i);
      if (s_u != s || set_union(s_i, s_d) != s) {
        fprintf(stderr, "FAIL SET %d set_union/inter/diff canonical ID mismatch\n", sid);
        failures++;
      }
      if (nk > 0) {
        V df = set_del_first(s);
        V d0 = set_del(s, VD(s)[0]);
        if (df != d0 || set_add(df, VD(s)[0]) != s) {
          fprintf(stderr, "FAIL SET %d set_del_first/set_del mismatch\n", sid);
          failures++;
        }
      }
      free(h1); free(h2);
    }
    free(efps);
  }

  for (int i = 0; i < n_vals; i++) {
    V v = vals_p[i];
    if (VK(v) != K_FCN) continue;
    uint32_t n = VN(v);
    const V *ks = tl_fkeys(v), *vs = tl_fvals(v);
    for (uint32_t j = 0; j < n; j++) {
      if (j > 0 && vcmp(ks[j - 1], ks[j]) >= 0) {
        fprintf(stderr, "FAIL FCN %d keys not strictly ascending at %u\n", i, j);
        failures++;
      }
      if (fcn_apply(v, ks[j]) != vs[j]) {
        fprintf(stderr, "FAIL FCN %d fcn_apply mismatch at %u\n", i, j);
        failures++;
      }
      if (VK(ks[j]) == K_STR && rec_get(v, ks[j]) != vs[j]) {
        fprintf(stderr, "FAIL REC %d rec_get mismatch at %u\n", i, j);
        failures++;
      }
    }
  }

  int n_subs;
  expect_hdr(f, "SUB");
  if (fscanf(f, "%d", &n_subs) != 1) return 2;
  for (int t = 0; t < n_subs; t++) {
    int bid, nsub;
    uint64_t sv_fp;
    if (fscanf(f, "%d %" SCNx64 " %d", &bid, &sv_fp, &nsub) != 3) return 2;
    V base = vals_p[bid];
    V lazy = set_subset(base);
    V forced = set_force(lazy);
    sub_checks++;
    if (fp_of(forced) != sv_fp) {
      fprintf(stderr, "FAIL SUBSET base %d FP64: tlc=%016" PRIx64 " c=%016" PRIx64 "\n", bid, sv_fp, fp_of(forced));
      failures++;
    }
    if ((int)VN(forced) != nsub) {
      fprintf(stderr, "FAIL SUBSET base %d count: tlc=%d c=%u\n", bid, nsub, VN(forced));
      failures++;
    }
    if (set_first(lazy) != VEMPTY_SET) {
      fprintf(stderr, "FAIL SUBSET base %d set_first != {}\n", bid);
      failures++;
    }
    uint32_t bn = VN(base);
    V *univ = bn ? malloc((size_t)bn * sizeof(V)) : NULL;
    for (uint32_t j = 0; j < bn; j++) univ[j] = VD(base)[bn - 1 - j];
    tl_sort_univ(univ, bn);
    for (uint32_t j = 0; j < bn; j++) {
      if (univ[j] != VD(base)[j] || tl_lpos(VD(base)[j], univ, bn) != (int)j) {
        fprintf(stderr, "FAIL SUBSET base %d tl_sort_univ/tl_lpos mismatch at %u\n", bid, j);
        failures++;
        break;
      }
    }
    for (int k = 0; k < nsub; k++) {
      uint64_t sfp;
      int scard;
      if (fscanf(f, "%" SCNx64 " %d", &sfp, &scard) != 2) return 2;
      uint64_t *efps = scard ? malloc((size_t)scard * sizeof(uint64_t)) : NULL;
      for (int j = 0; j < scard; j++) if (fscanf(f, "%" SCNx64, &efps[j]) != 1) return 2;
      sub_elems++;
      if (k < (int)VN(forced)) {
        V sub = VD(forced)[k];
        if (fp_of(sub) != sfp) {
          fprintf(stderr, "FAIL SUBSET base %d idx %d FP64: tlc=%016" PRIx64 " c=%016" PRIx64 "\n", bid, k, sfp, fp_of(sub));
          failures++;
        }
        if ((int)VN(sub) != scard) {
          fprintf(stderr, "FAIL SUBSET base %d idx %d card: tlc=%d c=%u\n", bid, k, scard, VN(sub));
          failures++;
        } else {
          for (int j = 0; j < scard; j++) {
            if (fp_of(VD(sub)[j]) != efps[j]) {
              fprintf(stderr, "FAIL SUBSET base %d idx %d elem %d mismatch\n", bid, k, j);
              failures++;
              break;
            }
          }
        }
        if (!set_mem(lazy, sub)) {
          fprintf(stderr, "FAIL SUBSET base %d idx %d set_mem=0\n", bid, k);
          failures++;
        }
        if (!set_subseteq(sub, base)) {
          fprintf(stderr, "FAIL SUBSET base %d idx %d set_subseteq=0\n", bid, k);
          failures++;
        }
        if (bn <= 64) {
          V um = tl_munbox(sub, univ, bn);
          if (um == VOOT || tl_mbox(um, univ, bn) != sub) {
            fprintf(stderr, "FAIL SUBSET base %d idx %d tl_mbox/tl_munbox mismatch\n", bid, k);
            failures++;
          }
        }
        if (k > 0 && vcmp(VD(forced)[k - 1], sub) >= 0) {
          fprintf(stderr, "FAIL SUBSET base %d idx %d not ascending\n", bid, k);
          failures++;
        }
      }
      free(efps);
    }
    free(univ);
  }

  int n_cho;
  expect_hdr(f, "CHO");
  if (fscanf(f, "%d", &n_cho) != 1) return 2;
  for (int t = 0; t < n_cho; t++) {
    int id, is_dom, has_first, has_hit, has_miss;
    uint64_t mask, first_fp, hit_fp, miss_fp, filt_fp, vhash;
    if (fscanf(f, "%d %d %" SCNx64 " %d %" SCNx64 " %d %" SCNx64 " %d %" SCNx64 " %" SCNx64 " %" SCNx64,
               &id, &is_dom, &mask, &has_first, &first_fp, &has_hit, &hit_fp, &has_miss, &miss_fp, &filt_fp, &vhash) != 11) return 2;
    cho_checks++;
    V target = vals_p[id];
    V s = is_dom ? fcn_domain(target) : set_bound(target, 2);
    uint32_t n = VN(s);
    const V *els = VD(s);

    if (has_first) {
      V f0 = set_first(is_dom ? fcn_domain(target) : set_bound(target, 2));
      if (fp_of(f0) != first_fp) {
        fprintf(stderr, "FAIL CHO %d set_first mismatch\n", id);
        failures++;
      }
    }

    int c_has_hit = 0, c_has_miss = 0;
    uint64_t c_hit_fp = 0, c_miss_fp = 0, c_vhash = 0xcbf29ce484222325ull;
    V *fbuf = n ? malloc((size_t)n * sizeof(V)) : NULL;
    size_t nf = 0;
    for (uint32_t i = 0; i < n; i++) {
      V e = els[i];
      uint64_t efp = fp_of(e);
      c_vhash = mix_hash(c_vhash, efp);
      if (pred_fp(efp, mask)) {
        if (!c_has_hit) { c_has_hit = 1; c_hit_fp = efp; }
        fbuf[nf++] = e;
      } else {
        if (!c_has_miss) { c_has_miss = 1; c_miss_fp = efp; }
      }
    }
    V c_fset = mk_set(fbuf, nf);
    free(fbuf);
    if (c_has_hit != has_hit || (has_hit && c_hit_fp != hit_fp)) {
      fprintf(stderr, "FAIL CHO %d choose_hit mismatch\n", id);
      failures++;
    }
    if (c_has_miss != has_miss || (has_miss && c_miss_fp != miss_fp)) {
      fprintf(stderr, "FAIL CHO %d forall_miss mismatch\n", id);
      failures++;
    }
    if (fp_of(c_fset) != filt_fp) {
      fprintf(stderr, "FAIL CHO %d filter_fp mismatch\n", id);
      failures++;
    }
    if (c_vhash != vhash) {
      fprintf(stderr, "FAIL CHO %d visit_hash mismatch\n", id);
      failures++;
    }
    if (is_dom) {
      const V *fk = tl_fkeys(target);
      uint64_t khash = 0xcbf29ce484222325ull;
      for (uint32_t i = 0; i < VN(target); i++) khash = mix_hash(khash, fp_of(fk[i]));
      if (khash != vhash) {
        fprintf(stderr, "FAIL CHO %d tl_fkeys order mismatch\n", id);
        failures++;
      }
    }
  }

  int n_perm;
  expect_hdr(f, "PERM");
  if (fscanf(f, "%d", &n_perm) != 1) return 2;
  for (int t = 0; t < n_perm; t++) {
    int a, b;
    if (fscanf(f, "%d %d", &a, &b) != 2) return 2;
    perm_checks++;
    V va = vals_p[a], vb = vals_p[b];
    V pa = VK(va) == K_LAZY ? set_force(va) : va;
    V pb = VK(vb) == K_LAZY ? set_force(vb) : vb;
    V ta = VK(vals_t[a]) == K_LAZY ? set_force(tl_persist(vals_t[a])) : tl_persist(vals_t[a]);
    V tb = VK(vals_t[b]) == K_LAZY ? set_force(tl_persist(vals_t[b])) : tl_persist(vals_t[b]);
    if (pa != pb || ta != pa || tb != pb) {
      fprintf(stderr, "FAIL PERM (%d,%d) canonical V mismatch: pa=%u pb=%u ta=%u tb=%u\n", a, b, pa, pb, ta, tb);
      failures++;
    }
    if (!veq(va, vb) || vcmp(va, vb) != 0) {
      fprintf(stderr, "FAIL PERM (%d,%d) veq/vcmp mismatch\n", a, b);
      failures++;
    }
    if (fp_of(va) != fp_of(vb) || fp_of(va) != nodes[a].tlc_fp || nodes[a].tlc_fp != nodes[b].tlc_fp) {
      fprintf(stderr, "FAIL PERM (%d,%d) FP64 mismatch\n", a, b);
      failures++;
    }
    char *sa = print_to_str(va), *sb = print_to_str(vb);
    if (strcmp(sa, sb) != 0) {
      fprintf(stderr, "FAIL PERM (%d,%d) tl_print mismatch: %s vs %s\n", a, b, sa, sb);
      failures++;
    }
    free(sa); free(sb);
  }

  V *canon_v = malloc((size_t)n_vals * sizeof(V));
  for (int i = 0; i < n_vals; i++) canon_v[i] = VK(vals_p[i]) == K_LAZY ? set_force(vals_p[i]) : vals_p[i];
  for (int i = 0; i < n_vals; i++) {
    for (int j = i + 1; j < n_vals; j++) {
      int same_v = (canon_v[i] == canon_v[j]);
      int same_fp = (nodes[i].tlc_fp == nodes[j].tlc_fp);
      if (same_v != same_fp) {
        char *sa = print_to_str(canon_v[i]), *sb = print_to_str(canon_v[j]);
        fprintf(stderr, "FAIL global FP64/V parity (%d,%d): same_v=%d same_fp=%d | a=%s | b=%s\n", i, j, same_v, same_fp, sa, sb);
        free(sa); free(sb);
        failures++;
      }
    }
  }
  free(canon_v);

  fclose(f);
  printf("order_oracle: vals=%d fp=%" PRIu64 " cmp=%" PRIu64 " (strfcn_repr=%" PRIu64 ") swo_triples=%" PRIu64 " sets=%" PRIu64 " subsets=%" PRIu64 " (%" PRIu64 " elems) choose=%" PRIu64 " perms=%" PRIu64 " fail=%" PRIu64 "\n",
         n_vals, fp_checks, cmp_checks, strfcn_diffs, swo_triples, set_checks, sub_checks, sub_elems, cho_checks, perm_checks, failures);
  return failures == 0 ? 0 : 1;
}
