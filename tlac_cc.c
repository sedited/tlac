#define _GNU_SOURCE
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef struct {
  char *d;
  size_t n;
  size_t cap;
} sb_t;

static void sb_init(sb_t *s) { s->d = NULL; s->n = 0; s->cap = 0; }
static void sb_free(sb_t *s) { free(s->d); s->d = NULL; s->n = s->cap = 0; }

static void sb_grow(sb_t *s, size_t add) {
  if (s->n + add + 1 <= s->cap) return;
  size_t nc = s->cap ? s->cap * 2 : 256;
  while (nc < s->n + add + 1) nc *= 2;
  char *nd = (char *)realloc(s->d, nc);
  if (!nd) _exit(125);
  s->d = nd;
  s->cap = nc;
}

static void sb_put(sb_t *s, const char *p, size_t n) {
  if (n == 0) return;
  sb_grow(s, n);
  memcpy(s->d + s->n, p, n);
  s->n += n;
  s->d[s->n] = 0;
}

static void sb_puts(sb_t *s, const char *p) { sb_put(s, p, strlen(p)); }
static void sb_putc(sb_t *s, char c) { sb_grow(s, 1); s->d[s->n++] = c; s->d[s->n] = 0; }

static const uint32_t sha_k[64] = {
  0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
  0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
  0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
  0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
  0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
  0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
  0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
  0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

typedef struct {
  uint32_t h[8];
  uint8_t buf[64];
  size_t blen;
  uint64_t total;
} sha256_t;

static uint32_t ror32(uint32_t x, unsigned n) { return (x >> n) | (x << (32u - n)); }

static void sha256_init(sha256_t *c) {
  c->h[0] = 0x6a09e667u; c->h[1] = 0xbb67ae85u; c->h[2] = 0x3c6ef372u; c->h[3] = 0xa54ff53au;
  c->h[4] = 0x510e527fu; c->h[5] = 0x9b05688cu; c->h[6] = 0x1f83d9abu; c->h[7] = 0x5be0cd19u;
  c->blen = 0; c->total = 0;
}

static void sha256_block(sha256_t *c, const uint8_t *b) {
  uint32_t w[64];
  for (int i = 0; i < 16; i++)
    w[i] = ((uint32_t)b[i*4] << 24) | ((uint32_t)b[i*4+1] << 16) | ((uint32_t)b[i*4+2] << 8) | b[i*4+3];
  for (int i = 16; i < 64; i++) {
    uint32_t s0 = ror32(w[i-15], 7) ^ ror32(w[i-15], 18) ^ (w[i-15] >> 3);
    uint32_t s1 = ror32(w[i-2], 17) ^ ror32(w[i-2], 19) ^ (w[i-2] >> 10);
    w[i] = w[i-16] + s0 + w[i-7] + s1;
  }
  uint32_t a=c->h[0], b0=c->h[1], cc=c->h[2], d=c->h[3], e=c->h[4], f=c->h[5], g=c->h[6], h=c->h[7];
  for (int i = 0; i < 64; i++) {
    uint32_t S1 = ror32(e, 6) ^ ror32(e, 11) ^ ror32(e, 25);
    uint32_t ch = (e & f) ^ ((~e) & g);
    uint32_t t1 = h + S1 + ch + sha_k[i] + w[i];
    uint32_t S0 = ror32(a, 2) ^ ror32(a, 13) ^ ror32(a, 22);
    uint32_t maj = (a & b0) ^ (a & cc) ^ (b0 & cc);
    uint32_t t2 = S0 + maj;
    h = g; g = f; f = e; e = d + t1; d = cc; cc = b0; b0 = a; a = t1 + t2;
  }
  c->h[0]+=a; c->h[1]+=b0; c->h[2]+=cc; c->h[3]+=d; c->h[4]+=e; c->h[5]+=f; c->h[6]+=g; c->h[7]+=h;
}

static void sha256_update(sha256_t *c, const void *data, size_t len) {
  const uint8_t *p = (const uint8_t *)data;
  c->total += len;
  while (len > 0) {
    size_t take = 64 - c->blen;
    if (take > len) take = len;
    memcpy(c->buf + c->blen, p, take);
    c->blen += take; p += take; len -= take;
    if (c->blen == 64) { sha256_block(c, c->buf); c->blen = 0; }
  }
}

static void sha256_hex(sha256_t *c, char out[65]) {
  uint64_t bits = c->total * 8;
  uint8_t pad = 0x80;
  sha256_update(c, &pad, 1);
  uint8_t z = 0;
  while (c->blen != 56) sha256_update(c, &z, 1);
  uint8_t lb[8];
  for (int i = 0; i < 8; i++) lb[i] = (uint8_t)(bits >> (56 - i * 8));
  sha256_update(c, lb, 8);
  static const char hx[] = "0123456789abcdef";
  for (int i = 0; i < 8; i++) {
    for (int j = 0; j < 8; j++) {
      out[i*8 + j] = hx[(c->h[i] >> (28 - j * 4)) & 0xf];
    }
  }
  out[64] = 0;
}

typedef struct {
  char **k;
  size_t cap;
  size_t n;
} strset_t;

static uint64_t fnv64(const char *s, size_t n) {
  uint64_t h = 14695981039346656037ull;
  for (size_t i = 0; i < n; i++) { h ^= (uint8_t)s[i]; h *= 1099511628211ull; }
  return h;
}

static void ss_init(strset_t *t, size_t cap) {
  t->cap = cap < 16 ? 16 : cap;
  t->n = 0;
  t->k = (char **)calloc(t->cap, sizeof(char *));
  if (!t->k) _exit(125);
}

static void ss_free(strset_t *t) {
  for (size_t i = 0; i < t->cap; i++) free(t->k[i]);
  free(t->k);
  t->k = NULL; t->cap = t->n = 0;
}

static void ss_grow(strset_t *t) {
  size_t oc = t->cap;
  char **ok = t->k;
  t->cap = oc * 2;
  t->k = (char **)calloc(t->cap, sizeof(char *));
  if (!t->k) _exit(125);
  for (size_t i = 0; i < oc; i++) {
    if (!ok[i]) continue;
    uint64_t h = fnv64(ok[i], strlen(ok[i]));
    size_t idx = (size_t)(h & (t->cap - 1));
    while (t->k[idx]) idx = (idx + 1) & (t->cap - 1);
    t->k[idx] = ok[i];
  }
  free(ok);
}

static int ss_addn(strset_t *t, const char *s, size_t n) {
  if ((t->n + 1) * 2 >= t->cap) ss_grow(t);
  uint64_t h = fnv64(s, n);
  size_t idx = (size_t)(h & (t->cap - 1));
  while (t->k[idx]) {
    if (strlen(t->k[idx]) == n && memcmp(t->k[idx], s, n) == 0) return 0;
    idx = (idx + 1) & (t->cap - 1);
  }
  char *cp = (char *)malloc(n + 1);
  if (!cp) _exit(125);
  memcpy(cp, s, n); cp[n] = 0;
  t->k[idx] = cp;
  t->n++;
  return 1;
}

static int ss_has(const strset_t *t, const char *s) {
  size_t n = strlen(s);
  uint64_t h = fnv64(s, n);
  size_t idx = (size_t)(h & (t->cap - 1));
  while (t->k[idx]) {
    if (strlen(t->k[idx]) == n && memcmp(t->k[idx], s, n) == 0) return 1;
    idx = (idx + 1) & (t->cap - 1);
  }
  return 0;
}

static int is_id0(char c) { return isalpha((unsigned char)c) || c == '_'; }
static int is_id1(char c) { return isalnum((unsigned char)c) || c == '_'; }

static void collect_idents(strset_t *t, const char *s, size_t n) {
  size_t i = 0;
  while (i < n) {
    char c = s[i];
    if (c == '"') {
      i++;
      while (i < n && s[i] != '"') { if (s[i] == '\\' && i + 1 < n) i++; i++; }
      if (i < n) i++;
      continue;
    }
    if (c == '\'') {
      i++;
      while (i < n && s[i] != '\'') { if (s[i] == '\\' && i + 1 < n) i++; i++; }
      if (i < n) i++;
      continue;
    }
    if (is_id0(c)) {
      size_t j = i + 1;
      while (j < n && is_id1(s[j])) j++;
      ss_addn(t, s + i, j - i);
      i = j;
      continue;
    }
    i++;
  }
}

typedef struct {
  char *line;
  char **names;
  int nnames;
} ext_t;

typedef struct {
  char *name;
  char *body;
  size_t len;
  int dedicated;
} func_t;

static int has_word_prefix(const char *s, const char *w) {
  size_t l = strlen(w);
  return strncmp(s, w, l) == 0 && (s[l] == 0 || isspace((unsigned char)s[l]) || s[l] == '(' || s[l] == '{');
}

static const char *skip_ws(const char *p) {
  while (*p == ' ' || *p == '\t') p++;
  return p;
}

static void strip_token(const char *s, size_t n, const char *tok, sb_t *out) {
  size_t tl = strlen(tok);
  int done = 0;
  for (size_t i = 0; i < n; ) {
    if (!done && i + tl <= n && memcmp(s + i, tok, tl) == 0 &&
        (i == 0 || !is_id1(s[i-1])) &&
        (i + tl == n || !is_id1(s[i+tl]))) {
      i += tl;
      while (i < n && (s[i] == ' ' || s[i] == '\t')) i++;
      done = 1;
      continue;
    }
    sb_putc(out, s[i++]);
  }
}

static char *extract_fn_name(const char *sig, size_t n) {
  const char *lp = (const char *)memchr(sig, '(', n);
  if (!lp) return NULL;
  const char *p = lp;
  while (p > sig && isspace((unsigned char)p[-1])) p--;
  const char *end = p;
  while (p > sig && is_id1(p[-1])) p--;
  if (p == end) return NULL;
  char *r = (char *)malloc((size_t)(end - p) + 1);
  if (!r) _exit(125);
  memcpy(r, p, (size_t)(end - p));
  r[end - p] = 0;
  return r;
}

static void extract_var_names(const char *lhs, char ***out_names, int *out_n) {
  *out_names = NULL; *out_n = 0;
  const char *p = lhs;
  int cap = 4;
  char **arr = (char **)malloc(sizeof(char *) * cap);
  if (!arr) _exit(125);
  const char *fp = strstr(lhs, "(*");
  if (fp) {
    fp += 2;
    while (*fp) {
      while (*fp && isspace((unsigned char)*fp)) fp++;
      if (has_word_prefix(fp, "const")) { fp += 5; continue; }
      break;
    }
    const char *st = fp;
    while (*fp && is_id1(*fp)) fp++;
    if (fp > st) {
      arr[0] = strndup(st, (size_t)(fp - st));
      *out_names = arr; *out_n = 1;
      return;
    }
  }
  while (*p) {
    const char *seg_end = p;
    int pd = 0, bd = 0;
    while (*seg_end) {
      if (*seg_end == '(') pd++;
      else if (*seg_end == ')') pd--;
      else if (*seg_end == '[') bd++;
      else if (*seg_end == ']') bd--;
      else if ((*seg_end == ',' || *seg_end == ';') && pd == 0 && bd == 0) break;
      seg_end++;
    }
    const char *q = seg_end;
    while (q > p) {
      q--;
      if (*q == ']') {
        int b = 1;
        while (q > p && b > 0) { q--; if (*q == ']') b++; else if (*q == '[') b--; }
        continue;
      }
      if (is_id1(*q)) {
        const char *end = q + 1;
        while (q > p && is_id1(q[-1])) q--;
        if (*out_n >= cap) { cap *= 2; arr = (char **)realloc(arr, sizeof(char *) * cap); if (!arr) _exit(125); }
        arr[(*out_n)++] = strndup(q, (size_t)(end - q));
        break;
      }
    }
    if (!*seg_end || *seg_end == ';') break;
    p = seg_end + 1;
  }
  *out_names = arr;
}

static int is_dedicated_fn(const char *name, size_t len) {
  if (len >= 8192) return 1;
  static const char *const ded[] = {
    "tl_consts", "tl_init", "tl_next", "tl_inv", "tl_invc", "tl_invb",
    "tl_act", "tl_initprop", "tl_cons", "tl_acons", "tl_max", "tl_view",
    "tl_pack", "tl_unpack", "tl_boxall", "tl_sym_tables", "tl_canon_t",
    "tl_canon_pack", "tl_sym_canon", NULL
  };
  for (int i = 0; ded[i]; i++) if (strcmp(name, ded[i]) == 0) return 1;
  if (strncmp(name, "tl_nb_", 6) == 0) return 1;
  return 0;
}

static void add_ext(ext_t **exts, int *nexts, int *ecap, strset_t *seen, const char *line, char **names, int nnames) {
  if (!ss_addn(seen, line, strlen(line))) {
    for (int i = 0; i < nnames; i++) free(names[i]);
    free(names);
    return;
  }
  if (*nexts >= *ecap) {
    *ecap = *ecap ? *ecap * 2 : 64;
    *exts = (ext_t *)realloc(*exts, sizeof(ext_t) * (*ecap));
    if (!*exts) _exit(125);
  }
  (*exts)[*nexts].line = strdup(line);
  (*exts)[*nexts].names = names;
  (*exts)[*nexts].nnames = nnames;
  (*nexts)++;
}

static void add_func(func_t **fns, int *nfns, int *fcap, const char *name, const char *body, size_t len) {
  if (*nfns >= *fcap) {
    *fcap = *fcap ? *fcap * 2 : 64;
    *fns = (func_t *)realloc(*fns, sizeof(func_t) * (*fcap));
    if (!*fns) _exit(125);
  }
  (*fns)[*nfns].name = strdup(name);
  (*fns)[*nfns].body = (char *)malloc(len + 1);
  if (!(*fns)[*nfns].body) _exit(125);
  memcpy((*fns)[*nfns].body, body, len);
  (*fns)[*nfns].body[len] = 0;
  (*fns)[*nfns].len = len;
  (*fns)[*nfns].dedicated = is_dedicated_fn(name, len);
  (*nfns)++;
}

static int block_has_forbidden(const char *s, size_t n) {
  size_t i = 0;
  while (i < n) {
    char c = s[i];
    if (c == '"') {
      i++; while (i < n && s[i] != '"') { if (s[i] == '\\' && i + 1 < n) i++; i++; }
      if (i < n) i++; continue;
    }
    if (c == '\'') {
      i++; while (i < n && s[i] != '\'') { if (s[i] == '\\' && i + 1 < n) i++; i++; }
      if (i < n) i++; continue;
    }
    if (is_id0(c)) {
      size_t j = i + 1;
      while (j < n && is_id1(s[j])) j++;
      size_t l = j - i;
      if ((l == 6 && memcmp(s + i, "return", 6) == 0) ||
          (l == 4 && memcmp(s + i, "goto", 4) == 0) ||
          (l == 4 && memcmp(s + i, "_eps", 4) == 0)) return 1;
      i = j; continue;
    }
    i++;
  }
  return 0;
}

static int outline_tl_next(const char *body, size_t len, sb_t *new_next,
                           func_t **fns, int *nfns, int *fcap,
                           ext_t **exts, int *nexts, int *ecap, strset_t *seen_ext) {
  if (len <= 4096) return 0;
  const char *open1 = (const char *)memchr(body, '{', len);
  if (!open1) return 0;
  int depth = 0, in_s = 0, in_c = 0;
  size_t pos = (size_t)(open1 - body);
  size_t first_d3 = 0;
  typedef struct { size_t a, b; } span_t;
  span_t *spans = NULL;
  int nsp = 0, scap = 0;
  size_t cur_a = 0;
  int in_d3 = 0;
  for (size_t i = pos; i < len; i++) {
    char c = body[i];
    if (in_s) { if (c == '\\' && i + 1 < len) i++; else if (c == '"') in_s = 0; continue; }
    if (in_c) { if (c == '\\' && i + 1 < len) i++; else if (c == '\'') in_c = 0; continue; }
    if (c == '"') { in_s = 1; continue; }
    if (c == '\'') { in_c = 1; continue; }
    if (c == '{') {
      depth++;
      if (depth == 3 && !in_d3) {
        if (!first_d3) first_d3 = i;
        cur_a = i;
        in_d3 = 1;
      }
    } else if (c == '}') {
      if (depth == 3 && in_d3) {
        if (nsp >= scap) { scap = scap ? scap * 2 : 16; spans = (span_t *)realloc(spans, sizeof(span_t) * scap); if (!spans) _exit(125); }
        spans[nsp].a = cur_a;
        spans[nsp].b = i + 1;
        nsp++;
        in_d3 = 0;
      }
      depth--;
    }
  }
  if (nsp < 2 || !first_d3) { free(spans); return 0; }
  const char *pre_start = open1 + 1;
  const char *pre_end = body + first_d3;
  const char *p = pre_start;
  while (p < pre_end) {
    while (p < pre_end && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
    if (p >= pre_end) break;
    const char *eol = p;
    while (eol < pre_end && *eol != '\n') eol++;
    size_t ll = (size_t)(eol - p);
    while (ll > 0 && (p[ll-1] == ' ' || p[ll-1] == '\t' || p[ll-1] == '\r')) ll--;
    int ok = 0;
    if (ll == 1 && p[0] == '{') ok = 1;
    else if (ll >= 8 && memcmp(p, "TL_SITE(", 8) == 0) ok = 1;
    else if (ll >= 16 && memcmp(p, "const V *_eps = ", 16) == 0) ok = 1;
    if (!ok) { free(spans); return 0; }
    p = eol < pre_end ? eol + 1 : pre_end;
  }
  int outlined = 0;
  strset_t seen_nb;
  ss_init(&seen_nb, 32);
  sb_init(new_next);
  size_t prev = 0;
  for (int i = 0; i < nsp; i++) {
    size_t a = spans[i].a, b = spans[i].b, blen = b - a;
    if (blen < 2048 || block_has_forbidden(body + a, blen)) continue;
    sha256_t sh;
    sha256_init(&sh);
    sha256_update(&sh, body + a, blen);
    char hex[65];
    sha256_hex(&sh, hex);
    char fname[32];
    snprintf(fname, sizeof(fname), "tl_nb_%.12s", hex);
    sb_put(new_next, body + prev, a - prev);
    sb_puts(new_next, fname);
    sb_puts(new_next, "(s0, s1);");
    prev = b;
    outlined++;
    if (ss_addn(&seen_nb, fname, strlen(fname))) {
      sb_t fb; sb_init(&fb);
      sb_puts(&fb, "void "); sb_puts(&fb, fname); sb_puts(&fb, "(V *s0, V *s1) ");
      sb_put(&fb, body + a, blen);
      sb_putc(&fb, '\n');
      add_func(fns, nfns, fcap, fname, fb.d, fb.n);
      sb_free(&fb);
      char proto[128];
      snprintf(proto, sizeof(proto), "extern void %s(V *s0, V *s1);\n", fname);
      char **nm = (char **)malloc(sizeof(char *));
      nm[0] = strdup(fname);
      add_ext(exts, nexts, ecap, seen_ext, proto, nm, 1);
    }
  }
  ss_free(&seen_nb);
  free(spans);
  if (outlined == 0) { sb_free(new_next); return 0; }
  sb_put(new_next, body + prev, len - prev);
  return 1;
}

static char *read_file_all(const char *path, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (!f) return NULL;
  if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
  long sz = ftell(f);
  if (sz < 0) { fclose(f); return NULL; }
  rewind(f);
  char *b = (char *)malloc((size_t)sz + 1);
  if (!b) { fclose(f); return NULL; }
  size_t r = fread(b, 1, (size_t)sz, f);
  fclose(f);
  b[r] = 0;
  *out_len = r;
  return b;
}

static void mkdir_p(const char *p) {
  if (mkdir(p, 0755) == 0 || errno == EEXIST) return;
  char *dup = strdup(p);
  for (char *q = dup + 1; *q; q++) {
    if (*q == '/') { *q = 0; mkdir(dup, 0755); *q = '/'; }
  }
  mkdir(dup, 0755);
  free(dup);
}

static void update_brace_depth(const char *s, size_t n, int *depth, int *in_s, int *in_c) {
  for (size_t i = 0; i < n; i++) {
    char c = s[i];
    if (*in_s) { if (c == '\\' && i + 1 < n) i++; else if (c == '"') *in_s = 0; continue; }
    if (*in_c) { if (c == '\\' && i + 1 < n) i++; else if (c == '\'') *in_c = 0; continue; }
    if (c == '"') *in_s = 1;
    else if (c == '\'') *in_c = 1;
    else if (c == '{') (*depth)++;
    else if (c == '}') (*depth)--;
  }
}

static int hash_file(const char *p, char hex[65]) {
  int fd = open(p, O_RDONLY);
  if (fd < 0) return 0;
  sha256_t sh;
  sha256_init(&sh);
  uint8_t buf[16384];
  uint64_t total = 0;
  for (;;) {
    ssize_t r = read(fd, buf, sizeof(buf));
    if (r < 0) {
      if (errno == EINTR) continue;
      close(fd);
      return 0;
    }
    if (r == 0) break;
    sha256_update(&sh, buf, (size_t)r);
    total += (uint64_t)r;
  }
  close(fd);
  if (total == 0) return 0;
  sha256_hex(&sh, hex);
  return 1;
}

static int valid_obj_file(const char *obj_path, const char *sum_path) {
  int fd = open(sum_path, O_RDONLY);
  if (fd < 0) {
    unlink(obj_path);
    return 0;
  }
  char expect[65];
  ssize_t r = read(fd, expect, 65);
  close(fd);
  char actual[65];
  if (r != 64 || !hash_file(obj_path, actual) || memcmp(actual, expect, 64) != 0) {
    unlink(obj_path);
    unlink(sum_path);
    return 0;
  }
  utimensat(AT_FDCWD, obj_path, NULL, 0);
  return 1;
}

static int store_obj(const char *tmp_o, const char *obj_path, const char *tmp_sum, const char *sum_path) {
  char hex[65];
  if (!hash_file(tmp_o, hex)) {
    unlink(tmp_o);
    return 0;
  }
  int fd = open(tmp_sum, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd < 0) {
    unlink(tmp_o);
    return 0;
  }
  size_t off = 0;
  while (off < 64) {
    ssize_t w = write(fd, hex + off, 64 - off);
    if (w < 0) {
      if (errno == EINTR) continue;
      close(fd);
      unlink(tmp_sum);
      unlink(tmp_o);
      return 0;
    }
    off += (size_t)w;
  }
  close(fd);
  if (rename(tmp_o, obj_path) != 0) {
    unlink(tmp_o);
    unlink(tmp_sum);
    return 0;
  }
  if (rename(tmp_sum, sum_path) != 0) {
    unlink(tmp_sum);
    return 0;
  }
  return 1;
}

typedef struct {
  char *src;
  size_t src_len;
  char sub_dir[512];
  char obj_path[512];
  char sum_path[512];
  char tmp_c[512];
  char tmp_o[512];
  char tmp_sum[512];
  int hit;
} job_t;

typedef struct {
  char *obj_path;
  char *sum_path;
  uint64_t size;
  time_t mtime_sec;
  long mtime_nsec;
  int keep;
} gc_ent_t;

static int cmp_gc_ent(const void *a, const void *b) {
  const gc_ent_t *x = (const gc_ent_t *)a;
  const gc_ent_t *y = (const gc_ent_t *)b;
  if (x->mtime_sec != y->mtime_sec) return x->mtime_sec < y->mtime_sec ? -1 : 1;
  if (x->mtime_nsec != y->mtime_nsec) return x->mtime_nsec < y->mtime_nsec ? -1 : 1;
  return 0;
}

static void maybe_gc(const char *cache_dir, const job_t *jobs, int nchunks) {
  long max_mb = 256;
  const char *em = getenv("TLAC_CACHE_MAX_MB");
  if (em && *em) max_mb = strtol(em, NULL, 10);
  if (max_mb <= 0) return;
  uint64_t max_bytes = (uint64_t)max_mb * 1024ull * 1024ull;

  long grace = 300;
  const char *eg = getenv("TLAC_CACHE_GRACE_SEC");
  if (eg && *eg) grace = strtol(eg, NULL, 10);
  if (grace < 0) grace = 0;

  char lock_path[512];
  snprintf(lock_path, sizeof(lock_path), "%s/.gc.lock", cache_dir);
  int lfd = open(lock_path, O_CREAT | O_RDWR, 0644);
  if (lfd < 0) return;
  if (flock(lfd, LOCK_EX | LOCK_NB) != 0) {
    close(lfd);
    return;
  }

  time_t now = time(NULL);
  time_t iv = grace < 60 ? (time_t)grace : 60;
  if (iv > 0) {
    char tbuf[32];
    ssize_t r = pread(lfd, tbuf, sizeof(tbuf) - 1, 0);
    if (r > 0) {
      tbuf[r] = 0;
      long long last = strtoll(tbuf, NULL, 10);
      if (last > 0 && now - (time_t)last < iv) {
        flock(lfd, LOCK_UN);
        close(lfd);
        return;
      }
    }
  }
  if (ftruncate(lfd, 0) == 0) {
    lseek(lfd, 0, SEEK_SET);
    dprintf(lfd, "%lld\n", (long long)now);
  }

  strset_t keep;
  ss_init(&keep, 64);
  for (int i = 0; i < nchunks; i++) ss_addn(&keep, jobs[i].obj_path, strlen(jobs[i].obj_path));

  gc_ent_t *ents = NULL;
  size_t nents = 0, cap = 0;
  uint64_t total_bytes = 0;
  time_t tmp_grace = grace > 60 ? (time_t)grace : 60;

  DIR *top = opendir(cache_dir);
  if (top) {
    struct dirent *de;
    while ((de = readdir(top)) != NULL) {
      if (strlen(de->d_name) != 2 || !isxdigit((unsigned char)de->d_name[0]) || !isxdigit((unsigned char)de->d_name[1])) continue;
      char sub[512];
      snprintf(sub, sizeof(sub), "%s/%s", cache_dir, de->d_name);
      DIR *sd = opendir(sub);
      if (!sd) continue;
      struct dirent *fe;
      while ((fe = readdir(sd)) != NULL) {
        size_t fl = strlen(fe->d_name);
        if (fl == 34 && memcmp(fe->d_name + 32, ".o", 2) == 0) {
          char op[1024], sp[1024];
          snprintf(op, sizeof(op), "%s/%s", sub, fe->d_name);
          snprintf(sp, sizeof(sp), "%s/%.32s.sum", sub, fe->d_name);
          struct stat st;
          if (lstat(op, &st) == 0 && S_ISREG(st.st_mode)) {
            if (nents >= cap) {
              cap = cap ? cap * 2 : 128;
              ents = (gc_ent_t *)realloc(ents, sizeof(gc_ent_t) * cap);
              if (!ents) break;
            }
            ents[nents].obj_path = strdup(op);
            ents[nents].sum_path = strdup(sp);
            ents[nents].size = (uint64_t)st.st_size;
            ents[nents].mtime_sec = st.st_mtim.tv_sec;
            ents[nents].mtime_nsec = st.st_mtim.tv_nsec;
            ents[nents].keep = ss_has(&keep, op);
            total_bytes += (uint64_t)st.st_size;
            nents++;
          }
        } else if (fl > 34 && fe->d_name[32] == '.') {
          char tp[1024];
          snprintf(tp, sizeof(tp), "%s/%s", sub, fe->d_name);
          struct stat st;
          if (lstat(tp, &st) == 0 && S_ISREG(st.st_mode) && now - st.st_mtim.tv_sec > tmp_grace) {
            unlink(tp);
          }
        }
      }
      closedir(sd);
    }
    closedir(top);
  }

  if (total_bytes > max_bytes && ents) {
    qsort(ents, nents, sizeof(gc_ent_t), cmp_gc_ent);
    for (size_t i = 0; i < nents && total_bytes > max_bytes; i++) {
      if (ents[i].keep) continue;
      if (grace > 0 && now - ents[i].mtime_sec <= grace) break;
      unlink(ents[i].obj_path);
      unlink(ents[i].sum_path);
      if (total_bytes >= ents[i].size) total_bytes -= ents[i].size;
      else total_bytes = 0;
    }
  }

  for (size_t i = 0; i < nents; i++) {
    free(ents[i].obj_path);
    free(ents[i].sum_path);
  }
  free(ents);
  ss_free(&keep);
  flock(lfd, LOCK_UN);
  close(lfd);
}

int main(int argc, char **argv) {
  if (argc < 11) return 2;
  const char *cache_dir = argv[1];
  int max_jobs = atoi(argv[2]);
  if (max_jobs < 1) max_jobs = 1;
  const char *flag_hash = argv[3];
  const char *model_c = argv[4];
  const char *out_path = argv[5];
  const char *mode_arg = argv[6];
  int hit_only = 0;
  int is_ar = 0;
  if (strcmp(mode_arg, "ar") == 0) { is_ar = 1; }
  else if (strcmp(mode_arg, "ar-hit") == 0) { is_ar = 1; hit_only = 1; }
  else if (strcmp(mode_arg, "bin-hit") == 0) { hit_only = 1; }
  const char *cc_bin = argv[7];
  const char *ar_bin = argv[8];
  int sep1 = -1, sep2 = -1;
  for (int i = 9; i < argc; i++) {
    if (strcmp(argv[i], "--") == 0) {
      if (sep1 < 0) sep1 = i;
      else { sep2 = i; break; }
    }
  }
  if (sep1 < 0 || sep2 < 0) return 2;
  char **cflags = argv + sep1 + 1;
  int ncflags = sep2 - sep1 - 1;
  char **extra_objs = argv + sep2 + 1;
  int nextra = argc - sep2 - 1;

  size_t mlen = 0;
  char *msrc = read_file_all(model_c, &mlen);
  if (!msrc) return 2;

  sb_t base_hdr, inline_hdr, data_defs;
  sb_init(&base_hdr); sb_init(&inline_hdr); sb_init(&data_defs);
  ext_t *exts = NULL; int nexts = 0, ecap = 0;
  func_t *fns = NULL; int nfns = 0, fcap = 0;
  strset_t seen_ext; ss_init(&seen_ext, 256);

  size_t pos = 0;
  while (pos < mlen) {
    size_t ls = pos;
    while (pos < mlen && msrc[pos] != '\n') pos++;
    if (pos < mlen) pos++;
    size_t ll = pos - ls;
    const char *lp = msrc + ls;
    const char *tr = skip_ws(lp);
    if (tr >= lp + ll || *tr == '\n' || *tr == '\r') continue;

    if (*tr == '#') {
      size_t bs = ls, be = pos;
      while (be >= 2 && (msrc[be-2] == '\\' || (be >= 3 && msrc[be-2] == '\r' && msrc[be-3] == '\\')) && pos < mlen) {
        while (pos < mlen && msrc[pos] != '\n') pos++;
        if (pos < mlen) pos++;
        be = pos;
      }
      sb_put(&base_hdr, msrc + bs, be - bs);
      continue;
    }

    int is_inline = 0;
    {
      const char *q = tr;
      if (has_word_prefix(q, "TL_HOT")) { q = skip_ws(q + 6); }
      if (has_word_prefix(q, "static")) {
        q = skip_ws(q + 6);
        if (has_word_prefix(q, "inline")) is_inline = 1;
      }
    }
    if (is_inline) {
      size_t bs = ls;
      int depth = 0, in_s = 0, in_c = 0;
      update_brace_depth(lp, ll, &depth, &in_s, &in_c);
      while (pos < mlen && depth > 0) {
        size_t s2 = pos;
        while (pos < mlen && msrc[pos] != '\n') pos++;
        if (pos < mlen) pos++;
        update_brace_depth(msrc + s2, pos - s2, &depth, &in_s, &in_c);
      }
      sb_put(&inline_hdr, msrc + bs, pos - bs);
      continue;
    }

    if (has_word_prefix(tr, "typedef") || has_word_prefix(tr, "struct") || has_word_prefix(tr, "enum")) {
      size_t bs = ls;
      int depth = 0, in_s = 0, in_c = 0;
      update_brace_depth(lp, ll, &depth, &in_s, &in_c);
      while (pos < mlen) {
        size_t e = pos;
        while (e > bs && (msrc[e-1] == '\n' || msrc[e-1] == '\r' || msrc[e-1] == ' ' || msrc[e-1] == '\t')) e--;
        if (depth == 0 && e > bs && msrc[e-1] == ';') break;
        size_t s2 = pos;
        while (pos < mlen && msrc[pos] != '\n') pos++;
        if (pos < mlen) pos++;
        update_brace_depth(msrc + s2, pos - s2, &depth, &in_s, &in_c);
      }
      sb_put(&base_hdr, msrc + bs, pos - bs);
      continue;
    }

    const char *brace = (const char *)memchr(lp, '{', ll);
    const char *lparen = (const char *)memchr(lp, '(', ll);
    const char *eq = (const char *)memchr(lp, '=', ll);

    if (brace && lparen && lparen < brace && (!eq || eq > brace)) {
      size_t bs = ls;
      int depth = 0, in_s = 0, in_c = 0;
      update_brace_depth(lp, ll, &depth, &in_s, &in_c);
      while (pos < mlen && depth > 0) {
        size_t s2 = pos;
        while (pos < mlen && msrc[pos] != '\n') pos++;
        if (pos < mlen) pos++;
        update_brace_depth(msrc + s2, pos - s2, &depth, &in_s, &in_c);
      }
      size_t sig_len = (size_t)(brace - lp);
      while (sig_len > 0 && isspace((unsigned char)lp[sig_len - 1])) sig_len--;
      sb_t p1, p2, proto;
      sb_init(&p1); sb_init(&p2); sb_init(&proto);
      strip_token(lp, sig_len, "TL_HOT", &p1);
      strip_token(p1.d, p1.n, "static", &p2);
      sb_puts(&proto, "extern ");
      sb_put(&proto, p2.d, p2.n);
      sb_puts(&proto, ";\n");
      char *fname = extract_fn_name(p2.d, p2.n);
      if (!fname) { char fb[32]; snprintf(fb, sizeof(fb), "fn_%d", nfns); fname = strdup(fb); }
      char **nm = (char **)malloc(sizeof(char *));
      nm[0] = strdup(fname);
      add_ext(&exts, &nexts, &ecap, &seen_ext, proto.d, nm, 1);

      sb_t fbody; sb_init(&fbody);
      strip_token(lp, ll, "static", &fbody);
      sb_put(&fbody, msrc + ls + ll, pos - (ls + ll));

      if (strcmp(fname, "tl_next") == 0) {
        sb_t nn;
        if (outline_tl_next(fbody.d, fbody.n, &nn, &fns, &nfns, &fcap, &exts, &nexts, &ecap, &seen_ext)) {
          add_func(&fns, &nfns, &fcap, fname, nn.d, nn.n);
          sb_free(&nn);
        } else {
          add_func(&fns, &nfns, &fcap, fname, fbody.d, fbody.n);
        }
      } else {
        add_func(&fns, &nfns, &fcap, fname, fbody.d, fbody.n);
      }
      free(fname);
      sb_free(&p1); sb_free(&p2); sb_free(&proto); sb_free(&fbody);
      continue;
    }

    size_t trimmed_end = ll;
    while (trimmed_end > 0 && isspace((unsigned char)lp[trimmed_end - 1])) trimmed_end--;
    if (lparen && !eq && !brace && trimmed_end > 0 && lp[trimmed_end - 1] == ';') {
      sb_t p1, p2, proto;
      sb_init(&p1); sb_init(&p2); sb_init(&proto);
      strip_token(lp, trimmed_end, "TL_HOT", &p1);
      strip_token(p1.d, p1.n, "static", &p2);
      const char *q = skip_ws(p2.d);
      if (!has_word_prefix(q, "extern")) sb_puts(&proto, "extern ");
      sb_puts(&proto, q);
      sb_putc(&proto, '\n');
      char *fname = extract_fn_name(q, strlen(q));
      char **nm = NULL; int nn = 0;
      if (fname) { nm = (char **)malloc(sizeof(char *)); nm[0] = fname; nn = 1; }
      add_ext(&exts, &nexts, &ecap, &seen_ext, proto.d, nm, nn);
      sb_free(&p1); sb_free(&p2); sb_free(&proto);
      continue;
    }

    size_t bs = ls;
    int depth = 0, in_s = 0, in_c = 0;
    update_brace_depth(lp, ll, &depth, &in_s, &in_c);
    while (pos < mlen) {
      size_t e = pos;
      while (e > bs && (msrc[e-1] == '\n' || msrc[e-1] == '\r' || msrc[e-1] == ' ' || msrc[e-1] == '\t')) e--;
      if (depth == 0 && e > bs && msrc[e-1] == ';') break;
      size_t s2 = pos;
      while (pos < mlen && msrc[pos] != '\n') pos++;
      if (pos < mlen) pos++;
      update_brace_depth(msrc + s2, pos - s2, &depth, &in_s, &in_c);
    }
    const char *blk = msrc + bs;
    size_t blen = pos - bs;
    if (has_word_prefix(skip_ws(blk), "extern")) {
      sb_t el; sb_init(&el); sb_put(&el, blk, blen);
      char **nm = NULL; int nn = 0;
      extract_var_names(el.d, &nm, &nn);
      add_ext(&exts, &nexts, &ecap, &seen_ext, el.d, nm, nn);
      sb_free(&el);
      continue;
    }
    sb_t ns; sb_init(&ns);
    strip_token(blk, blen, "static", &ns);
    sb_put(&data_defs, ns.d, ns.n);
    const char *eqp = NULL;
    {
      int d2 = 0, s2 = 0, c2 = 0;
      for (size_t i = 0; i < ns.n; i++) {
        char c = ns.d[i];
        if (s2) { if (c == '\\' && i + 1 < ns.n) i++; else if (c == '"') s2 = 0; continue; }
        if (c2) { if (c == '\\' && i + 1 < ns.n) i++; else if (c == '\'') c2 = 0; continue; }
        if (c == '"') s2 = 1;
        else if (c == '\'') c2 = 1;
        else if (c == '(' || c == '[' || c == '{') d2++;
        else if (c == ')' || c == ']' || c == '}') d2--;
        else if (c == '=' && d2 == 0) { eqp = ns.d + i; break; }
      }
    }
    sb_t lhs; sb_init(&lhs);
    if (eqp) {
      size_t l = (size_t)(eqp - ns.d);
      while (l > 0 && isspace((unsigned char)ns.d[l - 1])) l--;
      sb_put(&lhs, ns.d, l);
      sb_putc(&lhs, ';');
    } else {
      size_t l = ns.n;
      while (l > 0 && isspace((unsigned char)ns.d[l - 1])) l--;
      sb_put(&lhs, ns.d, l);
    }
    sb_t ed; sb_init(&ed);
    sb_puts(&ed, "extern ");
    sb_puts(&ed, skip_ws(lhs.d));
    sb_putc(&ed, '\n');
    char **nm = NULL; int nn = 0;
    extract_var_names(skip_ws(lhs.d), &nm, &nn);
    add_ext(&exts, &nexts, &ecap, &seen_ext, ed.d, nm, nn);
    sb_free(&ns); sb_free(&lhs); sb_free(&ed);
  }
  free(msrc);

  strset_t inline_ids; ss_init(&inline_ids, 256);
  collect_idents(&inline_ids, inline_hdr.d ? inline_hdr.d : "", inline_hdr.n);
  collect_idents(&inline_ids, base_hdr.d ? base_hdr.d : "", base_hdr.n);

  typedef struct { sb_t body; } chunk_t;
  chunk_t *chunks = NULL; int nchunks = 0, ccap = 0;
  {
    ccap = 32;
    chunks = (chunk_t *)calloc((size_t)ccap, sizeof(chunk_t));
    sb_init(&chunks[0].body);
    sb_put(&chunks[0].body, data_defs.d ? data_defs.d : "", data_defs.n);
    nchunks = 1;
  }
  sb_t cur_grp; sb_init(&cur_grp);
  for (int i = 0; i < nfns; i++) {
    if (fns[i].dedicated) {
      if (cur_grp.n > 0) {
        if (nchunks >= ccap) { ccap *= 2; chunks = (chunk_t *)realloc(chunks, sizeof(chunk_t) * ccap); }
        chunks[nchunks++].body = cur_grp;
        sb_init(&cur_grp);
      }
      if (nchunks >= ccap) { ccap *= 2; chunks = (chunk_t *)realloc(chunks, sizeof(chunk_t) * ccap); }
      sb_init(&chunks[nchunks].body);
      sb_put(&chunks[nchunks].body, fns[i].body, fns[i].len);
      nchunks++;
    } else {
      if (cur_grp.n > 0 && cur_grp.n + fns[i].len > 16384) {
        if (nchunks >= ccap) { ccap *= 2; chunks = (chunk_t *)realloc(chunks, sizeof(chunk_t) * ccap); }
        chunks[nchunks++].body = cur_grp;
        sb_init(&cur_grp);
      }
      sb_put(&cur_grp, fns[i].body, fns[i].len);
    }
  }
  if (cur_grp.n > 0) {
    if (nchunks >= ccap) { ccap *= 2; chunks = (chunk_t *)realloc(chunks, sizeof(chunk_t) * ccap); }
    chunks[nchunks++].body = cur_grp;
    sb_init(&cur_grp);
  }
  sb_free(&cur_grp);

  job_t *jobs = (job_t *)calloc((size_t)nchunks, sizeof(job_t));
  if (!jobs) _exit(125);
  pid_t mypid = getpid();
  int nmiss = 0;
  int nhits = 0;

  for (int i = 0; i < nchunks; i++) {
    strset_t ids; ss_init(&ids, 256);
    collect_idents(&ids, chunks[i].body.d ? chunks[i].body.d : "", chunks[i].body.n);
    sb_t tu; sb_init(&tu);
    sb_put(&tu, base_hdr.d ? base_hdr.d : "", base_hdr.n);
    for (int j = 0; j < nexts; j++) {
      int needed = 0;
      if (exts[j].nnames == 0) needed = 1;
      else {
        for (int k = 0; k < exts[j].nnames; k++) {
          if (ss_has(&ids, exts[j].names[k]) || ss_has(&inline_ids, exts[j].names[k])) { needed = 1; break; }
        }
      }
      if (needed) sb_puts(&tu, exts[j].line);
    }
    sb_put(&tu, inline_hdr.d ? inline_hdr.d : "", inline_hdr.n);
    sb_put(&tu, chunks[i].body.d ? chunks[i].body.d : "", chunks[i].body.n);
    ss_free(&ids);

    sha256_t sh;
    sha256_init(&sh);
    sha256_update(&sh, flag_hash, strlen(flag_hash) + 1);
    sha256_update(&sh, tu.d, tu.n);
    char hex[65];
    sha256_hex(&sh, hex);
    snprintf(jobs[i].sub_dir, sizeof(jobs[i].sub_dir), "%s/%.2s", cache_dir, hex);
    snprintf(jobs[i].obj_path, sizeof(jobs[i].obj_path), "%s/%.32s.o", jobs[i].sub_dir, hex);
    snprintf(jobs[i].sum_path, sizeof(jobs[i].sum_path), "%s/%.32s.sum", jobs[i].sub_dir, hex);
    snprintf(jobs[i].tmp_c, sizeof(jobs[i].tmp_c), "%s/%.32s.%d.%d.c", jobs[i].sub_dir, hex, (int)mypid, i);
    snprintf(jobs[i].tmp_o, sizeof(jobs[i].tmp_o), "%s/%.32s.%d.%d.o", jobs[i].sub_dir, hex, (int)mypid, i);
    snprintf(jobs[i].tmp_sum, sizeof(jobs[i].tmp_sum), "%s/%.32s.%d.%d.sum", jobs[i].sub_dir, hex, (int)mypid, i);
    if (valid_obj_file(jobs[i].obj_path, jobs[i].sum_path)) {
      jobs[i].hit = 1;
      nhits++;
      sb_free(&tu);
    } else {
      jobs[i].hit = 0;
      jobs[i].src = tu.d;
      jobs[i].src_len = tu.n;
      nmiss++;
    }
    sb_free(&chunks[i].body);
  }
  free(chunks);

  if (hit_only && nhits * 2 < nchunks) {
    for (int i = 0; i < nchunks; i++) free(jobs[i].src);
    free(jobs);
    return 75;
  }

  int failed = 0;
  if (nmiss > 0) {
    mkdir_p(cache_dir);
    typedef struct { pid_t pid; int idx; } slot_t;
    slot_t *active = (slot_t *)calloc((size_t)max_jobs, sizeof(slot_t));
    int nact = 0;
    for (int i = 0; i < nchunks && !failed; i++) {
      if (jobs[i].hit) continue;
      if (valid_obj_file(jobs[i].obj_path, jobs[i].sum_path)) { jobs[i].hit = 1; nhits++; continue; }
      while (nact >= max_jobs) {
        int st = 0;
        pid_t wp = waitpid(-1, &st, 0);
        if (wp < 0) { if (errno == EINTR) continue; failed = 1; break; }
        for (int s = 0; s < nact; s++) {
          if (active[s].pid == wp) {
            int ji = active[s].idx;
            unlink(jobs[ji].tmp_c);
            if (WIFEXITED(st) && WEXITSTATUS(st) == 0 && store_obj(jobs[ji].tmp_o, jobs[ji].obj_path, jobs[ji].tmp_sum, jobs[ji].sum_path)) {
            } else {
              unlink(jobs[ji].tmp_o);
              unlink(jobs[ji].tmp_sum);
              failed = 1;
            }
            active[s] = active[--nact];
            break;
          }
        }
      }
      if (failed) break;
      mkdir_p(jobs[i].sub_dir);
      int fd = open(jobs[i].tmp_c, O_WRONLY | O_CREAT | O_TRUNC, 0644);
      if (fd < 0) { failed = 1; break; }
      size_t woff = 0;
      while (woff < jobs[i].src_len) {
        ssize_t w = write(fd, jobs[i].src + woff, jobs[i].src_len - woff);
        if (w < 0) { if (errno == EINTR) continue; failed = 1; break; }
        woff += (size_t)w;
      }
      close(fd);
      if (failed) { unlink(jobs[i].tmp_c); break; }
      pid_t p = fork();
      if (p < 0) { unlink(jobs[i].tmp_c); failed = 1; break; }
      if (p == 0) {
        char **av = (char **)malloc(sizeof(char *) * (ncflags + 6));
        int k = 0;
        av[k++] = (char *)cc_bin;
        for (int j = 0; j < ncflags; j++) av[k++] = cflags[j];
        av[k++] = "-c";
        av[k++] = jobs[i].tmp_c;
        av[k++] = "-o";
        av[k++] = jobs[i].tmp_o;
        av[k] = NULL;
        execvp(cc_bin, av);
        _exit(127);
      }
      active[nact].pid = p;
      active[nact].idx = i;
      nact++;
    }
    while (nact > 0) {
      int st = 0;
      pid_t wp = waitpid(-1, &st, 0);
      if (wp < 0) { if (errno == EINTR) continue; break; }
      for (int s = 0; s < nact; s++) {
        if (active[s].pid == wp) {
          int ji = active[s].idx;
          unlink(jobs[ji].tmp_c);
          if (!failed && WIFEXITED(st) && WEXITSTATUS(st) == 0 && store_obj(jobs[ji].tmp_o, jobs[ji].obj_path, jobs[ji].tmp_sum, jobs[ji].sum_path)) {
          } else {
            unlink(jobs[ji].tmp_o);
            unlink(jobs[ji].tmp_sum);
            failed = 1;
          }
          active[s] = active[--nact];
          break;
        }
      }
    }
    free(active);
  }
  if (failed) {
    for (int i = 0; i < nchunks; i++) free(jobs[i].src);
    free(jobs);
    return 1;
  }

  int link_rc = 0;
  if (is_ar) {
    unlink(out_path);
    char **av = (char **)malloc(sizeof(char *) * (nchunks + nextra + 4));
    int k = 0;
    av[k++] = (char *)ar_bin;
    av[k++] = "rcs";
    av[k++] = (char *)out_path;
    for (int i = 0; i < nchunks; i++) av[k++] = jobs[i].obj_path;
    for (int i = 0; i < nextra; i++) av[k++] = extra_objs[i];
    av[k] = NULL;
    pid_t p = fork();
    if (p == 0) { execvp(ar_bin, av); _exit(127); }
    int st = 0;
    while (waitpid(p, &st, 0) < 0 && errno == EINTR) {}
    link_rc = (WIFEXITED(st) && WEXITSTATUS(st) == 0) ? 0 : 1;
    free(av);
  } else {
    char **av = (char **)malloc(sizeof(char *) * (ncflags + nchunks + nextra + 4));
    int k = 0;
    av[k++] = (char *)cc_bin;
    for (int j = 0; j < ncflags; j++) {
      if (strcmp(cflags[j], "-I") == 0 && j + 1 < ncflags) { j++; continue; }
      if (strncmp(cflags[j], "-I", 2) == 0 || strncmp(cflags[j], "-D", 2) == 0) continue;
      av[k++] = cflags[j];
    }
    for (int i = 0; i < nchunks; i++) av[k++] = jobs[i].obj_path;
    for (int i = 0; i < nextra; i++) av[k++] = extra_objs[i];
    av[k++] = "-o";
    av[k++] = (char *)out_path;
    av[k] = NULL;
    pid_t p = fork();
    if (p == 0) { execvp(cc_bin, av); _exit(127); }
    int st = 0;
    while (waitpid(p, &st, 0) < 0 && errno == EINTR) {}
    link_rc = (WIFEXITED(st) && WEXITSTATUS(st) == 0) ? 0 : 1;
    free(av);
  }

  if (link_rc != 0 && nhits > 0) {
    for (int i = 0; i < nchunks; i++) {
      if (jobs[i].hit) {
        unlink(jobs[i].obj_path);
        unlink(jobs[i].sum_path);
      }
    }
    link_rc = 75;
  }

  if (link_rc == 0 && nmiss > 0) maybe_gc(cache_dir, jobs, nchunks);

  for (int i = 0; i < nchunks; i++) free(jobs[i].src);
  free(jobs);
  return link_rc;
}
