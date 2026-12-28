#define _GNU_SOURCE
#include <arpa/inet.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#ifdef __linux__
#include <sys/syscall.h>
#endif

#ifndef TLAC_CLIENT_SRC_HASH
#define TLAC_CLIENT_SRC_HASH ""
#endif

/* =========================================================================
 * Built-in FIPS 180-4 SHA-256 (zero external dependencies)
 * ========================================================================= */

typedef struct {
  uint32_t h[8];
  uint64_t total;
  uint8_t buf[64];
  size_t buflen;
} sha256_ctx;

static const uint32_t sha256_k[64] = {
  0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
  0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
  0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
  0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
  0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
  0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
  0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
  0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
  0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
  0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
  0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
  0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
  0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
  0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
  0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
  0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, unsigned n) {
  return (x >> n) | (x << (32u - n));
}

static void sha256_compress(uint32_t h[8], const uint8_t b[64]) {
  uint32_t w[64];
  for (int i = 0; i < 16; i++) {
    w[i] = ((uint32_t)b[i * 4] << 24) | ((uint32_t)b[i * 4 + 1] << 16) |
           ((uint32_t)b[i * 4 + 2] << 8) | (uint32_t)b[i * 4 + 3];
  }
  for (int i = 16; i < 64; i++) {
    uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
    uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
    w[i] = w[i - 16] + s0 + w[i - 7] + s1;
  }
  uint32_t a = h[0], bb = h[1], c = h[2], d = h[3];
  uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
  for (int i = 0; i < 64; i++) {
    uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
    uint32_t ch = (e & f) ^ ((~e) & g);
    uint32_t t1 = hh + S1 + ch + sha256_k[i] + w[i];
    uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
    uint32_t maj = (a & bb) ^ (a & c) ^ (bb & c);
    uint32_t t2 = S0 + maj;
    hh = g; g = f; f = e; e = d + t1;
    d = c; c = bb; bb = a; a = t1 + t2;
  }
  h[0] += a; h[1] += bb; h[2] += c; h[3] += d;
  h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

static void sha256_init(sha256_ctx *ctx) {
  ctx->h[0] = 0x6a09e667u; ctx->h[1] = 0xbb67ae85u;
  ctx->h[2] = 0x3c6ef372u; ctx->h[3] = 0xa54ff53au;
  ctx->h[4] = 0x510e527fu; ctx->h[5] = 0x9b05688cu;
  ctx->h[6] = 0x1f83d9abu; ctx->h[7] = 0x5be0cd19u;
  ctx->total = 0;
  ctx->buflen = 0;
}

static void sha256_update(sha256_ctx *ctx, const void *data, size_t len) {
  const uint8_t *p = (const uint8_t *)data;
  ctx->total += (uint64_t)len;
  if (ctx->buflen > 0) {
    size_t take = 64 - ctx->buflen;
    if (len < take) {
      memcpy(ctx->buf + ctx->buflen, p, len);
      ctx->buflen += len;
      return;
    }
    memcpy(ctx->buf + ctx->buflen, p, take);
    sha256_compress(ctx->h, ctx->buf);
    p += take;
    len -= take;
    ctx->buflen = 0;
  }
  while (len >= 64) {
    sha256_compress(ctx->h, p);
    p += 64;
    len -= 64;
  }
  if (len > 0) {
    memcpy(ctx->buf, p, len);
    ctx->buflen = len;
  }
}

static void sha256_update_str(sha256_ctx *ctx, const char *s) {
  if (s && *s) sha256_update(ctx, s, strlen(s));
}

static int sha256_update_file(sha256_ctx *ctx, const char *path) {
  int fd = open(path, O_RDONLY);
  if (fd < 0) return -1;
  uint8_t buf[65536];
  for (;;) {
    ssize_t r = read(fd, buf, sizeof(buf));
    if (r < 0) {
      if (errno == EINTR) continue;
      close(fd);
      return -1;
    }
    if (r == 0) break;
    sha256_update(ctx, buf, (size_t)r);
  }
  close(fd);
  return 0;
}

static void sha256_final_hex(sha256_ctx *ctx, char hex[65]) {
  static const char hx[] = "0123456789abcdef";
  uint64_t bits = ctx->total * 8u;
  uint8_t pad = 0x80u;
  sha256_update(ctx, &pad, 1);
  static const uint8_t zeros[64] = {0};
  if (ctx->buflen > 56) {
    sha256_update(ctx, zeros, 64 - ctx->buflen);
  }
  if (ctx->buflen < 56) {
    sha256_update(ctx, zeros, 56 - ctx->buflen);
  }
  uint8_t lenbe[8];
  for (int i = 0; i < 8; i++) lenbe[i] = (uint8_t)(bits >> (56 - i * 8));
  /* Directly append length block without changing ctx->total */
  memcpy(ctx->buf + 56, lenbe, 8);
  sha256_compress(ctx->h, ctx->buf);
  for (int i = 0; i < 8; i++) {
    uint32_t v = ctx->h[i];
    for (int j = 0; j < 8; j++) {
      hex[i * 8 + j] = hx[(v >> (28 - j * 4)) & 0xfu];
    }
  }
  hex[64] = 0;
}

static void sha256_mem_hex(const void *data, size_t len, char hex[65]) {
  sha256_ctx ctx;
  sha256_init(&ctx);
  sha256_update(&ctx, data, len);
  sha256_final_hex(&ctx, hex);
}

static int sha256_file_hex(const char *path, char hex[65]) {
  sha256_ctx ctx;
  sha256_init(&ctx);
  if (sha256_update_file(&ctx, path) < 0) return -1;
  sha256_final_hex(&ctx, hex);
  return 0;
}

/* =========================================================================
 * Dynamic string buffer & string vector
 * ========================================================================= */

typedef struct {
  char *p;
  size_t len;
  size_t cap;
} sbuf;

static void sb_init(sbuf *b) {
  b->p = NULL; b->len = 0; b->cap = 0;
}

static void sb_free(sbuf *b) {
  free(b->p); b->p = NULL; b->len = 0; b->cap = 0;
}

static void sb_reserve(sbuf *b, size_t need) {
  if (need <= b->cap) return;
  size_t ncap = b->cap ? b->cap * 2 : 128;
  while (ncap < need) ncap *= 2;
  char *np = (char *)realloc(b->p, ncap);
  if (!np) _exit(126);
  b->p = np;
  b->cap = ncap;
}

static void sb_addn(sbuf *b, const char *s, size_t n) {
  sb_reserve(b, b->len + n + 1);
  if (n > 0) memcpy(b->p + b->len, s, n);
  b->len += n;
  b->p[b->len] = 0;
}

static void sb_adds(sbuf *b, const char *s) {
  if (s) sb_addn(b, s, strlen(s));
}

static void sb_addc(sbuf *b, char c) {
  sb_reserve(b, b->len + 2);
  b->p[b->len++] = c;
  b->p[b->len] = 0;
}

static const char *sb_str(const sbuf *b) {
  return b->p ? b->p : "";
}

typedef struct {
  char **items;
  size_t len;
  size_t cap;
} svec;

static void sv_init(svec *v) {
  v->items = NULL; v->len = 0; v->cap = 0;
}

static void sv_push(svec *v, const char *s) {
  if (v->len == v->cap) {
    size_t ncap = v->cap ? v->cap * 2 : 16;
    char **ni = (char **)realloc(v->items, ncap * sizeof(char *));
    if (!ni) _exit(126);
    v->items = ni;
    v->cap = ncap;
  }
  char *dup = strdup(s);
  if (!dup) _exit(126);
  v->items[v->len++] = dup;
}

static void sv_free(svec *v) {
  for (size_t i = 0; i < v->len; i++) free(v->items[i]);
  free(v->items);
  v->items = NULL; v->len = 0; v->cap = 0;
}

static int cmp_cstr_ptr(const void *a, const void *b) {
  const char *sa = *(const char *const *)a;
  const char *sb = *(const char *const *)b;
  return strcmp(sa, sb);
}

static char *xstrdup(const char *s) {
  char *r = strdup(s ? s : "");
  if (!r) _exit(126);
  return r;
}

static char *path_join(const char *a, const char *b) {
  size_t la = strlen(a), lb = strlen(b);
  int need_slash = (la > 0 && a[la - 1] != '/');
  char *r = (char *)malloc(la + (size_t)need_slash + lb + 1);
  if (!r) _exit(126);
  memcpy(r, a, la);
  if (need_slash) r[la++] = '/';
  memcpy(r + la, b, lb + 1);
  return r;
}

/* =========================================================================
 * Filesystem, stat, path, and subprocess utilities
 * ========================================================================= */

static int write_all(int fd, const void *buf, size_t n) {
  const uint8_t *p = (const uint8_t *)buf;
  while (n > 0) {
    ssize_t w = write(fd, p, n);
    if (w < 0) { if (errno == EINTR) continue; return -1; }
    p += w; n -= (size_t)w;
  }
  return 0;
}

static int read_all(int fd, void *buf, size_t n) {
  uint8_t *p = (uint8_t *)buf;
  while (n > 0) {
    ssize_t r = read(fd, p, n);
    if (r < 0) { if (errno == EINTR) continue; return -1; }
    if (r == 0) return -1;
    p += r; n -= (size_t)r;
  }
  return 0;
}

static int is_dir(const char *p) {
  struct stat st;
  return p && *p && stat(p, &st) == 0 && S_ISDIR(st.st_mode);
}

static int is_reg(const char *p) {
  struct stat st;
  return p && *p && stat(p, &st) == 0 && S_ISREG(st.st_mode);
}

static int is_elf(const char *p) {
  int fd = open(p, O_RDONLY);
  if (fd < 0) return 0;
  uint8_t mag[4];
  ssize_t r = read(fd, mag, 4);
  close(fd);
  return r == 4 && mag[0] == 0x7f && mag[1] == 'E' && mag[2] == 'L' && mag[3] == 'F';
}

static int ends_with(const char *s, const char *suf) {
  size_t ls = strlen(s), lf = strlen(suf);
  return ls >= lf && memcmp(s + ls - lf, suf, lf) == 0;
}

static int stat_sig(const char *path, char *out, size_t cap) {
  struct stat st;
  if (stat(path, &st) != 0) return -1;
#ifdef __APPLE__
  long long msec = (long long)st.st_mtimespec.tv_sec;
  long mnsec = (long)st.st_mtimespec.tv_nsec;
  long long csec = (long long)st.st_ctimespec.tv_sec;
  long cnsec = (long)st.st_ctimespec.tv_nsec;
#else
  long long msec = (long long)st.st_mtim.tv_sec;
  long mnsec = (long)st.st_mtim.tv_nsec;
  long long csec = (long long)st.st_ctim.tv_sec;
  long cnsec = (long)st.st_ctim.tv_nsec;
#endif
  int n = snprintf(out, cap, "%llu:%llu:%lld:%lld.%09ld:%lld.%09ld",
                   (unsigned long long)st.st_dev,
                   (unsigned long long)st.st_ino,
                   (long long)st.st_size,
                   msec, mnsec, csec, cnsec);
  return (n > 0 && (size_t)n < cap) ? 0 : -1;
}

/* Returns 1 if stat succeeded and file is at least min_age_sec old (racy-clean safe),
 * 0 if stat succeeded but file was modified too recently, -1 on stat failure. */
static int stat_sig_aged(const char *path, char *out, size_t cap, int min_age_sec) {
  struct stat st;
  if (stat(path, &st) != 0) return -1;
#ifdef __APPLE__
  long long msec = (long long)st.st_mtimespec.tv_sec;
  long mnsec = (long)st.st_mtimespec.tv_nsec;
  long long csec = (long long)st.st_ctimespec.tv_sec;
  long cnsec = (long)st.st_ctimespec.tv_nsec;
#else
  long long msec = (long long)st.st_mtim.tv_sec;
  long mnsec = (long)st.st_mtim.tv_nsec;
  long long csec = (long long)st.st_ctim.tv_sec;
  long cnsec = (long)st.st_ctim.tv_nsec;
#endif
  int n = snprintf(out, cap, "%llu:%llu:%lld:%lld.%09ld:%lld.%09ld",
                   (unsigned long long)st.st_dev,
                   (unsigned long long)st.st_ino,
                   (long long)st.st_size,
                   msec, mnsec, csec, cnsec);
  if (n <= 0 || (size_t)n >= cap) return -1;
  long long now = (long long)time(NULL);
  long long latest = msec > csec ? msec : csec;
  return (now - latest >= (long long)min_age_sec) ? 1 : 0;
}

static int mkdir_p(const char *path) {
  if (!path || !*path) return -1;
  if (is_dir(path)) return 0;
  char *tmp = xstrdup(path);
  size_t len = strlen(tmp);
  while (len > 1 && tmp[len - 1] == '/') tmp[--len] = 0;
  for (char *p = tmp + 1; *p; p++) {
    if (*p == '/') {
      *p = 0;
      if (mkdir(tmp, 0777) < 0 && errno != EEXIST) {
        if (!is_dir(tmp)) { free(tmp); return -1; }
      }
      *p = '/';
    }
  }
  int rc = 0;
  if (mkdir(tmp, 0777) < 0 && errno != EEXIST) {
    if (!is_dir(tmp)) rc = -1;
  }
  free(tmp);
  return rc;
}

static int rm_rf(const char *path) {
  struct stat st;
  if (lstat(path, &st) < 0) return (errno == ENOENT) ? 0 : -1;
  if (!S_ISDIR(st.st_mode)) return unlink(path);
  DIR *d = opendir(path);
  if (!d) return -1;
  struct dirent *de;
  while ((de = readdir(d)) != NULL) {
    if (strcmp(de->d_name, ".") == 0 || strcmp(de->d_name, "..") == 0) continue;
    char *child = path_join(path, de->d_name);
    rm_rf(child);
    free(child);
  }
  closedir(d);
  return rmdir(path);
}

static int copy_file_follow(const char *src, const char *dst) {
  int in = open(src, O_RDONLY);
  if (in < 0) return -1;
  struct stat st;
  mode_t mode = 0644;
  if (fstat(in, &st) == 0) mode = st.st_mode & 0777;
  int out = open(dst, O_WRONLY | O_CREAT | O_TRUNC, mode);
  if (out < 0) { close(in); return -1; }
  uint8_t buf[65536];
  int ok = 0;
  for (;;) {
    ssize_t r = read(in, buf, sizeof(buf));
    if (r < 0) { if (errno == EINTR) continue; ok = -1; break; }
    if (r == 0) break;
    if (write_all(out, buf, (size_t)r) < 0) { ok = -1; break; }
  }
  close(in);
  if (close(out) < 0) ok = -1;
  return ok;
}

/* GNU realpath -m equivalent */
static char *realpath_m(const char *path, const char *cwd) {
  char *rp = realpath(path, NULL);
  if (rp) return rp;
  sbuf full;
  sb_init(&full);
  if (path[0] == '/') {
    sb_adds(&full, path);
  } else {
    sb_adds(&full, cwd);
    if (full.len == 0 || full.p[full.len - 1] != '/') sb_addc(&full, '/');
    sb_adds(&full, path);
  }
  /* Walk up from full until realpath succeeds */
  svec tail;
  sv_init(&tail);
  char *cur = xstrdup(sb_str(&full));
  sb_free(&full);
  char *base = NULL;
  for (;;) {
    base = realpath(cur, NULL);
    if (base) break;
    size_t l = strlen(cur);
    while (l > 1 && cur[l - 1] == '/') cur[--l] = 0;
    if (l <= 1) { base = xstrdup("/"); break; }
    char *sl = strrchr(cur, '/');
    if (!sl) { base = xstrdup("/"); break; }
    sv_push(&tail, sl + 1);
    if (sl == cur) {
      cur[1] = 0;
    } else {
      *sl = 0;
    }
  }
  free(cur);
  /* Append tail components in reverse order, normalizing . and .. */
  sbuf res;
  sb_init(&res);
  sb_adds(&res, base);
  free(base);
  for (size_t i = tail.len; i > 0; i--) {
    const char *comp = tail.items[i - 1];
    if (!*comp || strcmp(comp, ".") == 0) continue;
    if (strcmp(comp, "..") == 0) {
      while (res.len > 1 && res.p[res.len - 1] == '/') res.p[--res.len] = 0;
      char *sl = strrchr(res.p, '/');
      if (sl == res.p) { res.len = 1; res.p[1] = 0; }
      else if (sl) { res.len = (size_t)(sl - res.p); res.p[res.len] = 0; }
      continue;
    }
    if (res.len == 0 || res.p[res.len - 1] != '/') sb_addc(&res, '/');
    sb_adds(&res, comp);
    char *resolved = realpath(res.p, NULL);
    if (resolved) {
      res.len = 0;
      sb_adds(&res, resolved);
      free(resolved);
    }
  }
  sv_free(&tail);
  char *out = xstrdup(sb_str(&res));
  sb_free(&res);
  return out;
}

static char *find_in_path(const char *cmd) {
  if (!cmd || !*cmd) return NULL;
  if (strchr(cmd, '/')) {
    if (access(cmd, X_OK) == 0 && !is_dir(cmd)) return xstrdup(cmd);
    return NULL;
  }
  const char *envp = getenv("PATH");
  if (!envp) return NULL;
  const char *p = envp;
  for (;;) {
    const char *col = strchr(p, ':');
    size_t dlen = col ? (size_t)(col - p) : strlen(p);
    sbuf cand;
    sb_init(&cand);
    if (dlen == 0) sb_addc(&cand, '.');
    else sb_addn(&cand, p, dlen);
    if (cand.len > 0 && cand.p[cand.len - 1] != '/') sb_addc(&cand, '/');
    sb_adds(&cand, cmd);
    if (access(cand.p, X_OK) == 0 && !is_dir(cand.p)) {
      char *r = xstrdup(cand.p);
      sb_free(&cand);
      return r;
    }
    sb_free(&cand);
    if (!col) break;
    p = col + 1;
  }
  return NULL;
}

static int dir_has_tla(const char *dir) {
  DIR *d = opendir(dir);
  if (!d) return 0;
  struct dirent *de;
  int found = 0;
  while ((de = readdir(d)) != NULL) {
    if (de->d_name[0] == '.') continue;
    if (ends_with(de->d_name, ".tla")) { found = 1; break; }
  }
  closedir(d);
  return found;
}

static void list_dir_reg_sorted(const char *dir, const char *suffix, svec *out) {
  DIR *d = opendir(dir);
  if (!d) return;
  struct dirent *de;
  while ((de = readdir(d)) != NULL) {
    if (de->d_name[0] == '.') continue;
    if (suffix && !ends_with(de->d_name, suffix)) continue;
    char *fp = path_join(dir, de->d_name);
    if (is_reg(fp)) sv_push(out, de->d_name);
    free(fp);
  }
  closedir(d);
  if (out->len > 1) qsort(out->items, out->len, sizeof(char *), cmp_cstr_ptr);
}

static char *read_file_all(const char *path, size_t *out_len) {
  const size_t max_bytes = 64u << 20;
  int fd = open(path, O_RDONLY);
  if (fd < 0) return NULL;
  struct stat st;
  size_t cap = 4096;
  if (fstat(fd, &st) == 0 && st.st_size > 0 && (size_t)st.st_size <= max_bytes) {
    cap = (size_t)st.st_size + 1;
  }
  char *buf = (char *)malloc(cap);
  if (!buf) { close(fd); return NULL; }
  size_t len = 0;
  for (;;) {
    if (len + 1 >= cap) {
      if (len >= max_bytes) { free(buf); close(fd); return NULL; }
      size_t ncap = (cap > max_bytes / 2) ? (max_bytes + 1) : (cap * 2);
      if (ncap <= cap) { free(buf); close(fd); return NULL; }
      char *nb = (char *)realloc(buf, ncap);
      if (!nb) { free(buf); close(fd); return NULL; }
      buf = nb;
      cap = ncap;
    }
    ssize_t r = read(fd, buf + len, cap - len - 1);
    if (r < 0) { if (errno == EINTR) continue; free(buf); close(fd); return NULL; }
    if (r == 0) break;
    len += (size_t)r;
  }
  close(fd);
  buf[len] = 0;
  if (out_len) *out_len = len;
  return buf;
}

static int write_file_atomic(const char *path, const void *data, size_t len) {
  size_t pl = strlen(path);
  char *tmp = (char *)malloc(pl + 32);
  if (!tmp) return -1;
  snprintf(tmp, pl + 32, "%s.tmp.%ld", path, (long)getpid());
  int fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd < 0) { free(tmp); return -1; }
  int ok = write_all(fd, data, len);
  if (close(fd) < 0) ok = -1;
  if (ok == 0) {
    if (rename(tmp, path) < 0) { unlink(tmp); ok = -1; }
  } else {
    unlink(tmp);
  }
  free(tmp);
  return ok;
}

/* Small multi-entry KV cache (max 16 entries, key\tvalue\n lines) */
static int kv_valid_field(const char *s) {
  for (const char *p = s; *p; p++) {
    if (*p == '\n' || *p == '\r' || *p == '\t') return 0;
  }
  return 1;
}

static int kv_cache_get(const char *path, const char *key, sbuf *val_out) {
  size_t len = 0;
  char *data = read_file_all(path, &len);
  if (!data) return 0;
  size_t klen = strlen(key);
  int found = 0;
  char *p = data;
  while (*p) {
    char *nl = strchr(p, '\n');
    size_t llen = nl ? (size_t)(nl - p) : strlen(p);
    if (llen > klen && memcmp(p, key, klen) == 0 && p[klen] == '\t') {
      val_out->len = 0;
      sb_addn(val_out, p + klen + 1, llen - klen - 1);
      found = 1;
      break;
    }
    if (!nl) break;
    p = nl + 1;
  }
  free(data);
  return found;
}

static void kv_cache_put(const char *path, const char *key, const char *val) {
  if (!kv_valid_field(key) || !kv_valid_field(val)) return;
  sbuf out;
  sb_init(&out);
  sb_adds(&out, key);
  sb_addc(&out, '\t');
  sb_adds(&out, val);
  sb_addc(&out, '\n');
  size_t len = 0;
  char *old = read_file_all(path, &len);
  if (old) {
    size_t klen = strlen(key);
    int kept = 0;
    char *p = old;
    while (*p && kept < 15) {
      char *nl = strchr(p, '\n');
      size_t llen = nl ? (size_t)(nl - p) : strlen(p);
      if (llen > 0 && !(llen > klen && memcmp(p, key, klen) == 0 && p[klen] == '\t')) {
        sb_addn(&out, p, llen);
        sb_addc(&out, '\n');
        kept++;
      }
      if (!nl) break;
      p = nl + 1;
    }
    free(old);
  }
  write_file_atomic(path, sb_str(&out), out.len);
  sb_free(&out);
}

/* Split CC string (may contain spaces) + extra args into argv */
static void split_words_into(const char *s, svec *v) {
  const char *p = s;
  while (*p) {
    while (*p == ' ' || *p == '\t') p++;
    if (!*p) break;
    const char *q = p;
    while (*q && *q != ' ' && *q != '\t') q++;
    char *w = (char *)malloc((size_t)(q - p) + 1);
    if (!w) _exit(126);
    memcpy(w, p, (size_t)(q - p));
    w[q - p] = 0;
    sv_push(v, w);
    free(w);
    p = q;
  }
}

/* Run command and capture first line of stdout+stderr */
static int run_cmd_first_line(char *const argv[], int unset_jto, sbuf *line_out) {
  int pfd[2];
  if (pipe(pfd) < 0) return -1;
  pid_t pid = fork();
  if (pid < 0) { close(pfd[0]); close(pfd[1]); return -1; }
  if (pid == 0) {
    close(pfd[0]);
    int dn = open("/dev/null", O_RDONLY);
    if (dn >= 0) { dup2(dn, 0); if (dn > 2) close(dn); }
    dup2(pfd[1], 1);
    dup2(pfd[1], 2);
    if (pfd[1] > 2) close(pfd[1]);
    if (unset_jto) unsetenv("JAVA_TOOL_OPTIONS");
    execvp(argv[0], argv);
    _exit(127);
  }
  close(pfd[1]);
  line_out->len = 0;
  char buf[1024];
  int got_nl = 0;
  for (;;) {
    ssize_t r = read(pfd[0], buf, sizeof(buf));
    if (r < 0) { if (errno == EINTR) continue; break; }
    if (r == 0) break;
    if (!got_nl) {
      for (ssize_t i = 0; i < r; i++) {
        if (buf[i] == '\n') { got_nl = 1; break; }
        if (buf[i] != '\r' && line_out->len < 4096) sb_addc(line_out, buf[i]);
      }
    }
  }
  close(pfd[0]);
  int st = 0;
  while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
  return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

/* Run command with optional stdin content, silencing stdout/stderr */
static int run_cmd_silent(char *const argv[], const char *stdin_data) {
  int pfd[2] = {-1, -1};
  if (stdin_data && pipe(pfd) < 0) return -1;
  pid_t pid = fork();
  if (pid < 0) {
    if (stdin_data) { close(pfd[0]); close(pfd[1]); }
    return -1;
  }
  if (pid == 0) {
    if (stdin_data) {
      close(pfd[1]);
      dup2(pfd[0], 0);
      if (pfd[0] > 2) close(pfd[0]);
    } else {
      int dn = open("/dev/null", O_RDONLY);
      if (dn >= 0) { dup2(dn, 0); if (dn > 2) close(dn); }
    }
    int dn = open("/dev/null", O_WRONLY);
    if (dn >= 0) {
      dup2(dn, 1);
      dup2(dn, 2);
      if (dn > 2) close(dn);
    }
    execvp(argv[0], argv);
    _exit(127);
  }
  if (stdin_data) {
    close(pfd[0]);
    write_all(pfd[1], stdin_data, strlen(stdin_data));
    close(pfd[1]);
  }
  int st = 0;
  while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
  return WIFEXITED(st) ? WEXITSTATUS(st) : -1;
}

static int run_cc_compile_probe(const char *cc, const char *flag) {
  svec av;
  sv_init(&av);
  split_words_into(cc, &av);
  if (av.len == 0) { sv_free(&av); return 0; }
  sv_push(&av, flag);
  sv_push(&av, "-x");
  sv_push(&av, "c");
  sv_push(&av, "-");
  sv_push(&av, "-c");
  sv_push(&av, "-o");
  sv_push(&av, "/dev/null");
  char **argv = (char **)malloc((av.len + 1) * sizeof(char *));
  if (!argv) _exit(126);
  for (size_t i = 0; i < av.len; i++) argv[i] = av.items[i];
  argv[av.len] = NULL;
  int rc = run_cmd_silent(argv, NULL);
  free(argv);
  sv_free(&av);
  return rc == 0;
}

static int run_cc_lld_probe(const char *cc, int with_lto, const char *tmpdir) {
  svec av;
  sv_init(&av);
  split_words_into(cc, &av);
  if (av.len == 0) { sv_free(&av); return 0; }
  char tmpbin[PATH_MAX];
  int n = snprintf(tmpbin, sizeof(tmpbin), "%s/tlac_lld_probe_XXXXXX",
                   (tmpdir && *tmpdir) ? tmpdir : "/tmp");
  if (n <= 0 || (size_t)n >= sizeof(tmpbin)) { sv_free(&av); return 0; }
  int tfd = mkstemp(tmpbin);
  if (tfd < 0) { sv_free(&av); return 0; }
  close(tfd);
  if (with_lto) sv_push(&av, "-flto=auto");
  sv_push(&av, "-fuse-ld=lld");
  sv_push(&av, "-x");
  sv_push(&av, "c");
  sv_push(&av, "-");
  sv_push(&av, "-o");
  sv_push(&av, tmpbin);
  char **argv = (char **)malloc((av.len + 1) * sizeof(char *));
  if (!argv) _exit(126);
  for (size_t i = 0; i < av.len; i++) argv[i] = av.items[i];
  argv[av.len] = NULL;
  int rc = run_cmd_silent(argv, "int main(void){return 0;}\n");
  unlink(tmpbin);
  free(argv);
  sv_free(&av);
  return rc == 0;
}

static void compute_lld_key(const char *cc, const char *cc_rp, const char *cc_st, const char *ccv,
                            int with_lto, char key_out[65]) {
  char *lld_path = find_in_path("ld.lld");
  char *lld_rp = lld_path ? realpath(lld_path, NULL) : NULL;
  char lld_st[128] = "none";
  if (lld_rp) stat_sig(lld_rp, lld_st, sizeof(lld_st));
  const char *nix_cc = getenv("NIX_CC");
  const char *nix_cf = getenv("NIX_CFLAGS_COMPILE");
  const char *nix_ld = getenv("NIX_LDFLAGS");
  sha256_ctx ctx;
  sha256_init(&ctx);
  sha256_update_str(&ctx, "lld-v2|");
  sha256_update_str(&ctx, cc);
  sha256_update_str(&ctx, "|");
  sha256_update_str(&ctx, cc_rp ? cc_rp : "");
  sha256_update_str(&ctx, "|");
  sha256_update_str(&ctx, cc_st ? cc_st : "");
  sha256_update_str(&ctx, "|");
  sha256_update_str(&ctx, ccv);
  sha256_update_str(&ctx, with_lto ? "|lto1|" : "|lto0|");
  sha256_update_str(&ctx, lld_rp ? lld_rp : "none");
  sha256_update_str(&ctx, "|");
  sha256_update_str(&ctx, lld_st);
  sha256_update_str(&ctx, "|");
  sha256_update_str(&ctx, nix_cc ? nix_cc : "");
  sha256_update_str(&ctx, "|");
  sha256_update_str(&ctx, nix_cf ? nix_cf : "");
  sha256_update_str(&ctx, "|");
  sha256_update_str(&ctx, nix_ld ? nix_ld : "");
  sha256_final_hex(&ctx, key_out);
  free(lld_rp);
  free(lld_path);
}

static int read_lib_lld(const char *lib_dir, const char *lld_key, sbuf *ldf_out) {
  char *p = path_join(lib_dir, "lld");
  size_t len = 0;
  char *data = read_file_all(p, &len);
  free(p);
  if (!data) return 0;
  char *nl = strchr(data, '\n');
  int hit = 0;
  if (nl) {
    *nl = 0;
    if (strcmp(data, lld_key) == 0) {
      char *v = nl + 1;
      char *nl2 = strchr(v, '\n');
      if (nl2) *nl2 = 0;
      ldf_out->len = 0;
      sb_adds(ldf_out, v);
      hit = 1;
    }
  }
  free(data);
  return hit;
}

static int detect_cpu_tier(void) {
  struct utsname u;
  if (uname(&u) != 0 || strcmp(u.machine, "x86_64") != 0) return 0;
  int fd = open("/proc/cpuinfo", O_RDONLY);
  if (fd < 0) return 0;
  char buf[16384];
  ssize_t n = read(fd, buf, sizeof(buf) - 1);
  close(fd);
  if (n <= 0) return 0;
  buf[n] = 0;
  char *fl = NULL;
  for (char *ln = buf; ln && *ln; ) {
    if (strncmp(ln, "flags", 5) == 0 && (ln[5] == ' ' || ln[5] == '\t' || ln[5] == ':')) {
      fl = ln;
      break;
    }
    char *next = strchr(ln, '\n');
    ln = next ? next + 1 : NULL;
  }
  if (!fl) return 0;
  char *col = strchr(fl, ':');
  if (!col) return 0;
  char *nl = strchr(col, '\n');
  if (nl) *nl = 0;
  int f_avx512f = 0, f_avx512bw = 0, f_avx512vl = 0, f_avx512dq = 0;
  int f_avx512cd = 0, f_avx2 = 0, f_bmi2 = 0, f_popcnt = 0;
  char *p = col + 1;
  while (*p) {
    while (*p == ' ' || *p == '\t') p++;
    if (!*p) break;
    char *q = p;
    while (*q && *q != ' ' && *q != '\t') q++;
    size_t l = (size_t)(q - p);
    if (l == 7 && memcmp(p, "avx512f", 7) == 0) f_avx512f = 1;
    else if (l == 8 && memcmp(p, "avx512bw", 8) == 0) f_avx512bw = 1;
    else if (l == 8 && memcmp(p, "avx512vl", 8) == 0) f_avx512vl = 1;
    else if (l == 8 && memcmp(p, "avx512dq", 8) == 0) f_avx512dq = 1;
    else if (l == 8 && memcmp(p, "avx512cd", 8) == 0) f_avx512cd = 1;
    else if (l == 4 && memcmp(p, "avx2", 4) == 0) f_avx2 = 1;
    else if (l == 4 && memcmp(p, "bmi2", 4) == 0) f_bmi2 = 1;
    else if (l == 6 && memcmp(p, "popcnt", 6) == 0) f_popcnt = 1;
    p = q;
  }
  if (f_avx512f && f_avx512bw && f_avx512vl && f_avx512dq && f_avx512cd &&
      f_avx2 && f_bmi2 && f_popcnt) return 3;
  if (f_avx2 && f_bmi2 && f_popcnt) return 2;
  if (f_popcnt) return 1;
  return 0;
}

static void emit_z(const char *s) {
  if (s && *s) fwrite(s, 1, strlen(s), stdout);
  fputc(0, stdout);
}

static const char *env_nonempty(const char *name) {
  const char *v = getenv(name);
  return (v && *v) ? v : NULL;
}

/* =========================================================================
 * Mode: --prep <HERE> <CACHE> <NAME_ARG> <M> <C> <JAR> <PWD>
 * ========================================================================= */

static int cmd_prep(int argc, char **argv) {
  if (argc != 9) return 125;
  const char *here = argv[2];
  const char *cache = argv[3];
  const char *name_arg = argv[4];
  const char *mod = argv[5];
  const char *cfg = argv[6];
  const char *jar = argv[7];
  const char *cwd = argv[8];

  /* 1. Self-hash check against $HERE/tlac_client.c */
  char *client_src_path = path_join(here, "tlac_client.c");
  size_t client_src_len = 0;
  char *client_src = read_file_all(client_src_path, &client_src_len);
  free(client_src_path);
  if (!client_src) return 124;
  char cur_src_hash[65];
  sha256_mem_hex(client_src, client_src_len, cur_src_hash);
  size_t expected_hlen = strlen(TLAC_CLIENT_SRC_HASH);
  if (expected_hlen == 0 || strncmp(cur_src_hash, TLAC_CLIENT_SRC_HASH, expected_hlen) != 0) {
    free(client_src);
    return 124;
  }

  int no_cache = env_nonempty("TLAC_NO_CACHE") != NULL;
  int cache_writable = (!no_cache && is_dir(cache) && access(cache, W_OK) == 0);

  /* 2. Resolve SPECS, NAME, OUTD, O */
  const char *tlac_specs = env_nonempty("TLAC_SPECS");
  char *name = xstrdup(name_arg);
  sbuf raw_specs;
  sb_init(&raw_specs);
  if (tlac_specs) {
    sb_adds(&raw_specs, tlac_specs);
  } else {
    sbuf cand1, cand2;
    sb_init(&cand1);
    sb_adds(&cand1, here); sb_adds(&cand1, "/../../"); sb_adds(&cand1, name); sb_adds(&cand1, "/specs");
    sb_init(&cand2);
    sb_adds(&cand2, here); sb_adds(&cand2, "/../../components/"); sb_adds(&cand2, name); sb_adds(&cand2, "/specs");
    if (is_dir(sb_str(&cand1))) {
      sb_adds(&raw_specs, sb_str(&cand1));
    } else if (is_dir(sb_str(&cand2))) {
      sb_adds(&raw_specs, sb_str(&cand2));
    } else if (is_dir(name) && dir_has_tla(name)) {
      sb_adds(&raw_specs, name);
      char *nrp = realpath(name, NULL);
      if (nrp) {
        char *bn = strrchr(nrp, '/');
        if (bn && strcmp(bn + 1, "specs") == 0) {
          if (bn == nrp) nrp[1] = 0;
          else *bn = 0;
        }
        bn = strrchr(nrp, '/');
        free(name);
        name = xstrdup((bn && bn[1]) ? (bn + 1) : nrp);
        free(nrp);
      }
    } else {
      sb_adds(&raw_specs, here); sb_adds(&raw_specs, "/../../models/"); sb_adds(&raw_specs, name); sb_adds(&raw_specs, "/specs");
    }
    sb_free(&cand1);
    sb_free(&cand2);
  }

  sbuf raw_outd;
  sb_init(&raw_outd);
  const char *tla_out = env_nonempty("TLA_OUT");
  if (tla_out) {
    sb_adds(&raw_outd, tla_out);
  } else {
    sbuf mdir;
    sb_init(&mdir);
    sb_adds(&mdir, here); sb_adds(&mdir, "/../../models");
    if (is_dir(sb_str(&mdir))) {
      sb_adds(&raw_outd, here); sb_adds(&raw_outd, "/../../out");
    } else {
      sb_adds(&raw_outd, cwd); sb_adds(&raw_outd, "/out");
    }
    sb_free(&mdir);
  }

  char *specs = realpath_m(sb_str(&raw_specs), cwd);
  char *outd = realpath_m(sb_str(&raw_outd), cwd);
  sb_free(&raw_specs);
  sb_free(&raw_outd);

  if (!is_dir(specs)) {
    sbuf err;
    sb_init(&err);
    sb_adds(&err, "no spec directory ");
    sb_adds(&err, specs);
    emit_z("ERR");
    emit_z(sb_str(&err));
    sb_free(&err);
    free(specs); free(outd); free(name); free(client_src);
    return 0;
  }

  /* Check $SPECS/$C.cfg (and run $SPECS/../cfgs.py if needed) */
  sbuf cfg_path;
  sb_init(&cfg_path);
  sb_adds(&cfg_path, specs); sb_addc(&cfg_path, '/'); sb_adds(&cfg_path, cfg); sb_adds(&cfg_path, ".cfg");
  if (!is_reg(sb_str(&cfg_path))) {
    char *cfgs_py = path_join(specs, "../cfgs.py");
    if (is_reg(cfgs_py)) {
      char *py_argv[3] = { (char *)"python3", cfgs_py, NULL };
      run_cmd_silent(py_argv, NULL);
    }
    free(cfgs_py);
    if (!is_reg(sb_str(&cfg_path))) {
      sbuf err;
      sb_init(&err);
      sb_adds(&err, "no ");
      sb_adds(&err, sb_str(&cfg_path));
      emit_z("ERR");
      emit_z(sb_str(&err));
      sb_free(&err);
      sb_free(&cfg_path);
      free(specs); free(outd); free(name); free(client_src);
      return 0;
    }
  }

  sbuf o_dir;
  sb_init(&o_dir);
  sb_adds(&o_dir, outd); sb_adds(&o_dir, "/tlac/"); sb_adds(&o_dir, name); sb_addc(&o_dir, '/'); sb_adds(&o_dir, cfg);
  char *o_tmp = path_join(sb_str(&o_dir), "tmp");
  mkdir_p(o_tmp);
  free(o_tmp);

  /* 3. CC & CCV (cached for ELF binaries and immutable /nix/store/ wrappers) */
  const char *cc = env_nonempty("CC");
  if (cc) {
    const char *p = cc;
    while (*p == ' ' || *p == '\t') p++;
    if (!*p) cc = NULL;
  }
  if (!cc) cc = "cc";
  const char *nix_cc = getenv("NIX_CC");
  const char *nix_cf = getenv("NIX_CFLAGS_COMPILE");
  const char *nix_ld = getenv("NIX_LDFLAGS");
  int cc_has_ws = (strchr(cc, ' ') != NULL || strchr(cc, '\t') != NULL);
  char *cc_path = cc_has_ws ? NULL : find_in_path(cc);
  char *cc_rp = cc_path ? realpath(cc_path, NULL) : NULL;
  char cc_st[128] = "";
  int cc_cacheable = 0;
  if (!no_cache && cc_rp && stat_sig(cc_rp, cc_st, sizeof(cc_st)) == 0) {
    if (is_elf(cc_rp) || strncmp(cc_rp, "/nix/store/", 11) == 0) {
      cc_cacheable = 1;
    }
  }

  sbuf ccv;
  sb_init(&ccv);
  char ccv_key[65] = "";
  char *ccv_cache_path = path_join(cache, "ccv.cache");
  int ccv_hit = 0;
  if (cc_cacheable) {
    sha256_ctx kctx;
    sha256_init(&kctx);
    sha256_update_str(&kctx, "ccv-v1|");
    sha256_update_str(&kctx, cc_rp);
    sha256_update_str(&kctx, "|");
    sha256_update_str(&kctx, cc_st);
    sha256_update_str(&kctx, "|");
    sha256_update_str(&kctx, nix_cc ? nix_cc : "");
    sha256_update_str(&kctx, "|");
    sha256_update_str(&kctx, nix_cf ? nix_cf : "");
    sha256_update_str(&kctx, "|");
    sha256_update_str(&kctx, nix_ld ? nix_ld : "");
    sha256_final_hex(&kctx, ccv_key);
    ccv_hit = kv_cache_get(ccv_cache_path, ccv_key, &ccv);
  }
  if (!ccv_hit) {
    svec av;
    sv_init(&av);
    split_words_into(cc, &av);
    if (av.len > 0) {
      sv_push(&av, "--version");
      char **avp = (char **)malloc((av.len + 1) * sizeof(char *));
      if (!avp) _exit(126);
      for (size_t i = 0; i < av.len; i++) avp[i] = av.items[i];
      avp[av.len] = NULL;
      run_cmd_first_line(avp, 0, &ccv);
      free(avp);
    }
    sv_free(&av);
    if (cc_cacheable && cache_writable && ccv.len > 0) {
      kv_cache_put(ccv_cache_path, ccv_key, sb_str(&ccv));
    }
  }
  free(ccv_cache_path);

  /* 4. ARCHF (cached only when cc_cacheable) */
  sbuf archf;
  sb_init(&archf);
  const char *tlac_arch = env_nonempty("TLAC_ARCH");
  if (tlac_arch) {
    if (strcmp(tlac_arch, "none") == 0) {
      /* empty */
    } else if (tlac_arch[0] == '-') {
      sb_adds(&archf, tlac_arch);
    } else {
      sb_adds(&archf, "-march=");
      sb_adds(&archf, tlac_arch);
    }
  } else {
    int tier = detect_cpu_tier();
    if (tier == 1) {
      sb_adds(&archf, "-mpopcnt");
    } else if (tier >= 2) {
      char arch_key[65] = "";
      char *arch_cache_path = path_join(cache, "arch.cache");
      int ahit = 0;
      if (cc_cacheable) {
        sha256_ctx actx;
        sha256_init(&actx);
        sha256_update_str(&actx, "arch-v2|");
        sha256_update_str(&actx, cc_rp);
        sha256_update_str(&actx, "|");
        sha256_update_str(&actx, cc_st);
        sha256_update_str(&actx, "|");
        sha256_update_str(&actx, sb_str(&ccv));
        sha256_update_str(&actx, "|");
        sha256_update_str(&actx, nix_cc ? nix_cc : "");
        sha256_update_str(&actx, "|");
        sha256_update_str(&actx, nix_cf ? nix_cf : "");
        sha256_update_str(&actx, "|");
        sha256_update_str(&actx, nix_ld ? nix_ld : "");
        sha256_update_str(&actx, tier == 3 ? "|t3" : "|t2");
        sha256_final_hex(&actx, arch_key);
        sbuf aval;
        sb_init(&aval);
        if (kv_cache_get(arch_cache_path, arch_key, &aval)) {
          if (strcmp(sb_str(&aval), "NONE") != 0) sb_adds(&archf, sb_str(&aval));
          ahit = 1;
        }
        sb_free(&aval);
      }
      if (!ahit) {
        if (tier >= 3 && run_cc_compile_probe(cc, "-march=x86-64-v4")) {
          sb_adds(&archf, "-march=x86-64-v4");
        } else if (tier >= 2 && run_cc_compile_probe(cc, "-march=x86-64-v3")) {
          sb_adds(&archf, "-march=x86-64-v3");
        } else {
          sb_adds(&archf, "-mpopcnt");
        }
        if (cc_cacheable && cache_writable) {
          kv_cache_put(arch_cache_path, arch_key, archf.len ? sb_str(&archf) : "NONE");
        }
      }
      free(arch_cache_path);
    }
  }

  /* 5. CF, MF, FUZZ_LIB, TLAC_LTO, WORK_ON, WORK64_ON */
  sbuf cf, mf;
  sb_init(&cf); sb_init(&mf);
  sb_adds(&cf, "-O3 "); sb_adds(&cf, sb_str(&archf)); sb_adds(&cf, " -std=gnu11 -pthread -w");
  sb_adds(&mf, "-O1 "); sb_adds(&mf, sb_str(&archf)); sb_adds(&mf, " -std=gnu11 -pthread -w");

  const char *fuzz_lib = env_nonempty("TLAC_FUZZ_LIB");
  if (!fuzz_lib) fuzz_lib = env_nonempty("TLAC_LIB_ONLY");
  const char *tlac_lto = env_nonempty("TLAC_LTO");
  int lto_active = 0;
  if (tlac_lto && !fuzz_lib) {
    char lto_key[65] = "";
    char *lto_cache_path = path_join(cache, "ltoauto.cache");
    int lhit = 0;
    if (cc_cacheable) {
      sha256_ctx lctx;
      sha256_init(&lctx);
      sha256_update_str(&lctx, "ltoauto-v2|");
      sha256_update_str(&lctx, cc_rp);
      sha256_update_str(&lctx, "|");
      sha256_update_str(&lctx, cc_st);
      sha256_update_str(&lctx, "|");
      sha256_update_str(&lctx, sb_str(&ccv));
      sha256_update_str(&lctx, "|");
      sha256_update_str(&lctx, nix_cc ? nix_cc : "");
      sha256_update_str(&lctx, "|");
      sha256_update_str(&lctx, nix_cf ? nix_cf : "");
      sha256_update_str(&lctx, "|");
      sha256_update_str(&lctx, nix_ld ? nix_ld : "");
      sha256_final_hex(&lctx, lto_key);
      sbuf lval;
      sb_init(&lval);
      if (kv_cache_get(lto_cache_path, lto_key, &lval)) {
        lto_active = (strcmp(sb_str(&lval), "1") == 0);
        lhit = 1;
      }
      sb_free(&lval);
    }
    if (!lhit) {
      lto_active = run_cc_compile_probe(cc, "-flto=auto");
      if (cc_cacheable && cache_writable) kv_cache_put(lto_cache_path, lto_key, lto_active ? "1" : "0");
    }
    free(lto_cache_path);
    if (lto_active) {
      sb_adds(&cf, " -flto=auto");
      mf.len = 0;
      sb_adds(&mf, sb_str(&cf));
    }
  }

  if (env_nonempty("TLAC_COUNT"))       { sb_adds(&cf, " -DTLAC_COUNT");       sb_adds(&mf, " -DTLAC_COUNT"); }
  if (env_nonempty("TLAC_STATS"))       { sb_adds(&cf, " -DTLAC_STATS");       sb_adds(&mf, " -DTLAC_STATS"); }
  if (env_nonempty("TLAC_DUMP_DOT"))    { sb_adds(&cf, " -DTLAC_DUMP_DOT");    sb_adds(&mf, " -DTLAC_DUMP_DOT"); }
  if (env_nonempty("TLAC_NOFAST"))      { sb_adds(&cf, " -DTLAC_NOFAST");      sb_adds(&mf, " -DTLAC_NOFAST"); }
  if (env_nonempty("TLAC_ASSERT_LAZY")) { sb_adds(&cf, " -DTLAC_ASSERT_LAZY"); sb_adds(&mf, " -DTLAC_ASSERT_LAZY"); }
  if (env_nonempty("TLAC_ORACLE"))      { sb_adds(&cf, " -DTLAC_ORACLE");      sb_adds(&mf, " -DTLAC_ORACLE"); }

  int work_on = 0, work64_on = 0;
  const char *wc = env_nonempty("TLAC_WORK_CYCLE");
  const char *wm = env_nonempty("TLAC_WORK_MACRO");
  const char *wa = env_nonempty("TLAC_WORK_ACTION");
  if (!fuzz_lib && (wc || wm || wa)) {
    work_on = 1;
    sb_adds(&cf, " -DTLAC_WORK");
    sb_adds(&mf, " -DTLAC_WORK");
    const char *w64 = env_nonempty("TLAC_WORK64");
    if (w64 && strcmp(w64, "0") != 0) {
      work64_on = 1;
      sb_adds(&cf, " -DTLAC_WORK64");
      sb_adds(&mf, " -DTLAC_WORK64");
    }
  }
  if (fuzz_lib) {
    const char *fc = env_nonempty("TLAC_FUZZ_CFLAGS");
    sb_adds(&cf, " -DTLAC_FUZZ");
    sb_adds(&mf, " -DTLAC_FUZZ");
    if (fc) {
      sb_addc(&cf, ' '); sb_adds(&cf, fc);
      sb_addc(&mf, ' '); sb_adds(&mf, fc);
    }
  }

  /* 6. LK & LIB (hash rt files directly in C — zero racy-clean stat-cache hazard) */
  char *rt_dir = path_join(here, "rt");
  svec rt_files;
  sv_init(&rt_files);
  list_dir_reg_sorted(rt_dir, NULL, &rt_files);

  char lk[17] = "";
  {
    sha256_ctx ctx;
    sha256_init(&ctx);
    sha256_update_str(&ctx, cc);
    sha256_update_str(&ctx, " ");
    sha256_update_str(&ctx, sb_str(&ccv));
    sha256_update_str(&ctx, " ");
    sha256_update_str(&ctx, sb_str(&cf));
    sha256_update_str(&ctx, "|");
    sha256_update_str(&ctx, nix_cc ? nix_cc : "");
    sha256_update_str(&ctx, "|");
    sha256_update_str(&ctx, nix_cf ? nix_cf : "");
    sha256_update_str(&ctx, "|");
    sha256_update_str(&ctx, nix_ld ? nix_ld : "");
    sha256_update_str(&ctx, "\n");
    for (size_t i = 0; i < rt_files.len; i++) {
      sha256_update_str(&ctx, rt_files.items[i]);
      sha256_update_str(&ctx, "\n");
      char *fp = path_join(rt_dir, rt_files.items[i]);
      int rc = sha256_update_file(&ctx, fp);
      free(fp);
      if (rc < 0) _exit(125);
    }
    char h[65];
    sha256_final_hex(&ctx, h);
    memcpy(lk, h, 16);
    lk[16] = 0;
  }
  sv_free(&rt_files);
  free(rt_dir);

  sbuf lib_dir;
  sb_init(&lib_dir);
  sb_adds(&lib_dir, cache); sb_adds(&lib_dir, "/rt-"); sb_adds(&lib_dir, lk);

  /* 7. JV (cached only when java realpath is an ELF binary) */
  char *java_path = find_in_path("java");
  char *java_rp = java_path ? realpath(java_path, NULL) : NULL;
  char java_st[128] = "";
  int java_cacheable = 0;
  if (!no_cache && java_rp && stat_sig(java_rp, java_st, sizeof(java_st)) == 0 && is_elf(java_rp)) {
    java_cacheable = 1;
  }
  sbuf jv;
  sb_init(&jv);
  char jv_key[65] = "";
  char *jv_cache_path = path_join(cache, "jv.cache");
  int jv_hit = 0;
  if (java_cacheable) {
    sha256_ctx jctx;
    sha256_init(&jctx);
    sha256_update_str(&jctx, "jv-v1|");
    sha256_update_str(&jctx, java_rp);
    sha256_update_str(&jctx, "|");
    sha256_update_str(&jctx, java_st);
    sha256_final_hex(&jctx, jv_key);
    jv_hit = kv_cache_get(jv_cache_path, jv_key, &jv);
  }
  if (!jv_hit) {
    char *jav[3] = { (char *)"java", (char *)"-version", NULL };
    run_cmd_first_line(jav, 1, &jv);
    if (java_cacheable && cache_writable && jv.len > 0) {
      kv_cache_put(jv_cache_path, jv_key, sb_str(&jv));
    }
  }
  free(jv_cache_path);
  free(java_rp);
  free(java_path);

  /* 8. JH ($JAR hash, stat-cached with 2s racy-clean guard) */
  char *jar_rp = realpath_m(jar, cwd);
  char jar_st[128] = "";
  int jar_aged = stat_sig_aged(jar_rp, jar_st, sizeof(jar_st), 2);
  char jh[17] = "";
  char jh_key[65] = "";
  char *jh_cache_path = path_join(cache, "jh.cache");
  int jh_hit = 0;
  if (!no_cache && jar_aged == 1) {
    sha256_ctx jctx;
    sha256_init(&jctx);
    sha256_update_str(&jctx, "jh-v1|");
    sha256_update_str(&jctx, jar_rp);
    sha256_update_str(&jctx, "|");
    sha256_update_str(&jctx, jar_st);
    sha256_final_hex(&jctx, jh_key);
    sbuf jval;
    sb_init(&jval);
    if (kv_cache_get(jh_cache_path, jh_key, &jval) && jval.len == 16) {
      memcpy(jh, jval.p, 17);
      jh_hit = 1;
    }
    sb_free(&jval);
  }
  if (!jh_hit) {
    char h[65];
    if (sha256_file_hex(jar, h) < 0) _exit(125);
    memcpy(jh, h, 16);
    jh[16] = 0;
    if (jar_aged == 1 && cache_writable) kv_cache_put(jh_cache_path, jh_key, jh);
  }
  free(jh_cache_path);
  free(jar_rp);

  /* 9. CLS ($HERE java files hash directly in C — zero racy-clean stat-cache hazard) */
  svec java_files;
  sv_init(&java_files);
  list_dir_reg_sorted(here, ".java", &java_files);

  char clsh[17] = "";
  {
    sha256_ctx ctx;
    sha256_init(&ctx);
    sha256_update_str(&ctx, sb_str(&jv));
    sha256_update_str(&ctx, " ");
    sha256_update_str(&ctx, jh);
    sha256_update_str(&ctx, "\n");
    for (size_t i = 0; i < java_files.len; i++) {
      sha256_update_str(&ctx, java_files.items[i]);
      sha256_update_str(&ctx, "\n");
      char *fp = path_join(here, java_files.items[i]);
      int rc = sha256_update_file(&ctx, fp);
      free(fp);
      if (rc < 0) _exit(125);
    }
    char h[65];
    sha256_final_hex(&ctx, h);
    memcpy(clsh, h, 16);
    clsh[16] = 0;
  }
  sv_free(&java_files);

  sbuf cls_dir;
  sb_init(&cls_dir);
  sb_adds(&cls_dir, cache); sb_adds(&cls_dir, "/classes-"); sb_adds(&cls_dir, clsh);

  /* Optional DK (daemon key) if $CLS/cls.key already exists */
  char dk[17] = "";
  {
    char *ckf = path_join(sb_str(&cls_dir), "cls.key");
    size_t cklen = 0;
    char *ckdata = read_file_all(ckf, &cklen);
    free(ckf);
    if (ckdata && cklen > 0) {
      sha256_ctx dctx;
      sha256_init(&dctx);
      sha256_update_str(&dctx, jh);
      sha256_update_str(&dctx, " ");
      sha256_update_str(&dctx, sb_str(&jv));
      sha256_update_str(&dctx, "\n");
      sha256_update(&dctx, ckdata, cklen);
      char h[65];
      sha256_final_hex(&dctx, h);
      memcpy(dk, h, 16);
      dk[16] = 0;
    }
    free(ckdata);
  }

  /* 10. CLIENT path */
  char client_h[17];
  {
    sha256_ctx ctx;
    sha256_init(&ctx);
    sha256_update_str(&ctx, cc);
    sha256_update_str(&ctx, " ");
    sha256_update_str(&ctx, sb_str(&ccv));
    sha256_update_str(&ctx, "\n");
    sha256_update(&ctx, client_src, client_src_len);
    char h[65];
    sha256_final_hex(&ctx, h);
    memcpy(client_h, h, 16);
    client_h[16] = 0;
  }
  free(client_src);
  sbuf client_path;
  sb_init(&client_path);
  sb_adds(&client_path, cache); sb_adds(&client_path, "/client-"); sb_adds(&client_path, client_h);

  /* 11. TLA_LIBRARY hashes (native SHA-256 directly on .tla files — zero stale stat bugs!) */
  svec lib_dirs, lib_hashes;
  sv_init(&lib_dirs);
  sv_init(&lib_hashes);
  char lh[33] = "";
  const char *tla_lib = env_nonempty("TLA_LIBRARY");
  if (tla_lib) {
    const char *p = tla_lib;
    for (;;) {
      const char *col = strchr(p, ':');
      size_t dlen = col ? (size_t)(col - p) : strlen(p);
      if (dlen > 0) {
        char *d = (char *)malloc(dlen + 1);
        if (!d) _exit(126);
        memcpy(d, p, dlen);
        d[dlen] = 0;
        if (is_dir(d)) {
          sv_push(&lib_dirs, d);
          svec lfs;
          sv_init(&lfs);
          list_dir_reg_sorted(d, ".tla", &lfs);
          char dh[33];
          if (lfs.len == 0) {
            memcpy(dh, "e3b0c44298fc1c149afbf4c8996fb924", 33);
          } else {
            sha256_ctx dctx;
            sha256_init(&dctx);
            for (size_t i = 0; i < lfs.len; i++) {
              char *fp = path_join(d, lfs.items[i]);
              char fh[65];
              if (sha256_file_hex(fp, fh) < 0) { free(fp); _exit(125); }
              {
                int esc = (strchr(lfs.items[i], '\\') != NULL || strchr(lfs.items[i], '\n') != NULL);
                if (esc) sha256_update(&dctx, "\\", 1);
                sha256_update(&dctx, fh, 64);
                sha256_update(&dctx, "  ", 2);
                if (esc) {
                  for (const char *q = lfs.items[i]; *q; q++) {
                    if (*q == '\\') sha256_update(&dctx, "\\\\", 2);
                    else if (*q == '\n') sha256_update(&dctx, "\\n", 2);
                    else sha256_update(&dctx, q, 1);
                  }
                } else {
                  sha256_update_str(&dctx, lfs.items[i]);
                }
                sha256_update(&dctx, "\n", 1);
              }
              free(fp);
            }
            char h[65];
            sha256_final_hex(&dctx, h);
            memcpy(dh, h, 32);
            dh[32] = 0;
          }
          sv_free(&lfs);
          sv_push(&lib_hashes, dh);
        }
        free(d);
      }
      if (!col) break;
      p = col + 1;
    }
    if (lib_hashes.len > 0) {
      sha256_ctx lctx;
      sha256_init(&lctx);
      for (size_t i = 0; i < lib_hashes.len; i++) {
        sha256_update_str(&lctx, lib_hashes.items[i]);
        sha256_update(&lctx, "\n", 1);
      }
      char h[65];
      sha256_final_hex(&lctx, h);
      memcpy(lh, h, 32);
      lh[32] = 0;
    }
  }

  /* 12. K (model/fuzzlib build key) */
  char k_hex[33];
  {
    sha256_ctx kctx;
    sha256_init(&kctx);
    sha256_update_str(&kctx, "k-v3|");
    sha256_update_str(&kctx, mod); sha256_update_str(&kctx, " ");
    sha256_update_str(&kctx, cc); sha256_update_str(&kctx, " ");
    sha256_update_str(&kctx, sb_str(&ccv)); sha256_update_str(&kctx, " ");
    sha256_update_str(&kctx, sb_str(&jv)); sha256_update_str(&kctx, " ");
    sha256_update_str(&kctx, lk); sha256_update_str(&kctx, " ");
    sha256_update_str(&kctx, jh); sha256_update_str(&kctx, " cls=");
    sha256_update_str(&kctx, clsh);
    sha256_update_str(&kctx, " nixcc="); sha256_update_str(&kctx, nix_cc ? nix_cc : "");
    sha256_update_str(&kctx, " nixcf="); sha256_update_str(&kctx, nix_cf ? nix_cf : "");
    sha256_update_str(&kctx, " nixld="); sha256_update_str(&kctx, nix_ld ? nix_ld : "");
    const char *cflags = env_nonempty("CFLAGS");
    if (cflags) { sha256_update_str(&kctx, " cflags "); sha256_update_str(&kctx, cflags); }
    const char *tmax = env_nonempty("TLAC_MAX");
    if (tmax) { sha256_update_str(&kctx, " max "); sha256_update_str(&kctx, tmax); }
    if (wc) { sha256_update_str(&kctx, " wc "); sha256_update_str(&kctx, wc); }
    if (wm) { sha256_update_str(&kctx, " wm "); sha256_update_str(&kctx, wm); }
    if (wa) { sha256_update_str(&kctx, " wa "); sha256_update_str(&kctx, wa); }
    if (work64_on) sha256_update_str(&kctx, " w64");
    if (env_nonempty("TLAC_NOFAST")) sha256_update_str(&kctx, " nofast");
    {
      const char *ns_env = env_nonempty("TLAC_NO_SHARD");
      if (ns_env && strcmp(ns_env, "0") != 0) sha256_update_str(&kctx, " noshard");
    }
    if (env_nonempty("TLAC_ASSERT_LAZY")) sha256_update_str(&kctx, " assertlazy");
    if (env_nonempty("TLAC_ORACLE")) sha256_update_str(&kctx, " oracle");
    if (fuzz_lib) sha256_update_str(&kctx, " fuzzlib");
    if (tla_lib) {
      sha256_update_str(&kctx, " lib ");
      sha256_update_str(&kctx, tla_lib);
      sha256_update_str(&kctx, " ");
      sha256_update_str(&kctx, lh);
    }
    sha256_update_str(&kctx, "\n");
    /* Hash tlac.sh directly (tiny ~25KB -> 0.05ms, zero stat-cache hazard) */
    char *tlac_sh_path = path_join(here, "tlac.sh");
    sha256_update_str(&kctx, "tlac.sh\n");
    if (sha256_update_file(&kctx, tlac_sh_path) < 0) _exit(125);
    free(tlac_sh_path);
    /* Hash all $SPECS .tla files + $SPECS/$C.cfg directly (zero stat-cache hazard) */
    svec spec_tlas;
    sv_init(&spec_tlas);
    list_dir_reg_sorted(specs, ".tla", &spec_tlas);
    for (size_t i = 0; i < spec_tlas.len; i++) {
      sha256_update(&kctx, "\0TLA:", 5);
      sha256_update_str(&kctx, spec_tlas.items[i]);
      sha256_update_str(&kctx, "\n");
      char *fp = path_join(specs, spec_tlas.items[i]);
      int rc = sha256_update_file(&kctx, fp);
      free(fp);
      if (rc < 0) _exit(125);
    }
    sv_free(&spec_tlas);
    sha256_update(&kctx, "\0CFG:", 5);
    sha256_update_str(&kctx, cfg);
    sha256_update_str(&kctx, "\n");
    if (sha256_update_file(&kctx, sb_str(&cfg_path)) < 0) _exit(125);
    char h[65];
    sha256_final_hex(&kctx, h);
    memcpy(k_hex, h, 32);
    k_hex[32] = 0;
  }

  /* 13. TARGET, KEYF, RT_B, RT_C, NEED_BUILD, BT */
  sbuf target, keyf;
  sb_init(&target); sb_init(&keyf);
  const char *rt_b, *rt_c;
  if (fuzz_lib) {
    sb_adds(&target, sb_str(&o_dir)); sb_adds(&target, "/libtlac_model.a");
    sb_adds(&keyf, sb_str(&o_dir)); sb_adds(&keyf, "/fuzzlib.key");
    rt_b = "fuzz_rt.o"; rt_c = "fuzz_rt.c";
  } else {
    sb_adds(&target, sb_str(&o_dir)); sb_adds(&target, "/model");
    sb_adds(&keyf, sb_str(&o_dir)); sb_adds(&keyf, "/model.key");
    rt_b = "bfs.o"; rt_c = "bfs.c";
  }

  int need_build = 1;
  sbuf bt;
  sb_init(&bt);
  if (!no_cache) {
    size_t kflen = 0;
    char *kfdata = read_file_all(sb_str(&keyf), &kflen);
    if (kfdata) {
      char *nl = strchr(kfdata, '\n');
      if (nl) *nl = 0;
      char *sp = strchr(kfdata, ' ');
      if (sp) *sp = 0;
      if (strcmp(kfdata, k_hex) == 0) {
        if (fuzz_lib) {
          char *frh = path_join(sb_str(&o_dir), "fuzz_rt.h");
          if (is_reg(sb_str(&target)) && is_reg(frh)) {
            need_build = 0;
            if (sp) sb_adds(&bt, sp + 1);
          }
          free(frh);
        } else {
          sbuf rpf;
          sb_init(&rpf);
          sb_adds(&rpf, sb_str(&target)); sb_adds(&rpf, ".replay");
          if (access(sb_str(&target), X_OK) == 0 && is_reg(sb_str(&rpf))) {
            size_t rplen = 0;
            char *rpdata = read_file_all(sb_str(&rpf), &rplen);
            if (rpdata) {
              char *lines[10] = {NULL};
              int nlines = 0;
              char *lp = rpdata;
              while (nlines < 10 && lp) {
                lines[nlines++] = lp;
                char *lnl = strchr(lp, '\n');
                if (lnl) { *lnl = 0; lp = lnl + 1; }
                else lp = NULL;
              }
              if (nlines >= 7) {
                const char *rclient = lines[0];
                const char *rcp = lines[5];
                const char *rcls = strrchr(rcp, ':');
                rcls = rcls ? (rcls + 1) : rcp;
                const char *rsnap = lines[6];
                const char *rlib = (nlines >= 10) ? lines[9] : "";
                char *tr_cls = path_join(rcls, "TlacReplay.class");
                sbuf rcfg;
                sb_init(&rcfg);
                sb_adds(&rcfg, rsnap); sb_addc(&rcfg, '/'); sb_adds(&rcfg, cfg); sb_adds(&rcfg, ".cfg");
                if (*rclient && strcmp(rclient, sb_str(&client_path)) == 0 && access(rclient, X_OK) == 0 &&
                    *rcls && is_dir(rcls) && is_reg(tr_cls) &&
                    *rsnap && is_dir(rsnap) && is_reg(sb_str(&rcfg))) {
                  int libs_ok = 1;
                  if (*rlib) {
                    const char *rp = rlib;
                    for (;;) {
                      const char *col = strchr(rp, ':');
                      size_t l = col ? (size_t)(col - rp) : strlen(rp);
                      char *rd = (char *)malloc(l + 1);
                      if (!rd) _exit(126);
                      memcpy(rd, rp, l);
                      rd[l] = 0;
                      if (!is_dir(rd)) { free(rd); libs_ok = 0; break; }
                      free(rd);
                      if (!col) break;
                      rp = col + 1;
                    }
                  }
                  if (libs_ok) {
                    need_build = 0;
                    if (sp) sb_adds(&bt, sp + 1);
                  }
                }
                sb_free(&rcfg);
                free(tr_cls);
              }
              free(rpdata);
            }
          }
          sb_free(&rpf);
        }
      }
      free(kfdata);
    }
  }

  /* 14. LDF (-fuse-ld=lld cache lookup; probe deferred until actual link if miss) */
  sbuf ldf;
  sb_init(&ldf);
  if (!fuzz_lib && need_build) {
    if (!cc_cacheable) {
      sb_adds(&ldf, "__PROBE__");
    } else {
      char lld_key[65];
      compute_lld_key(cc, cc_rp, cc_st, sb_str(&ccv), lto_active, lld_key);
      if (read_lib_lld(sb_str(&lib_dir), lld_key, &ldf)) {
        /* hit in $LIB/lld */
      } else {
        char *lld_cache_path = path_join(cache, "lld.cache");
        sbuf lval;
        sb_init(&lval);
        if (kv_cache_get(lld_cache_path, lld_key, &lval)) {
          if (strcmp(sb_str(&lval), "NONE") != 0) sb_adds(&ldf, sb_str(&lval));
        } else {
          sb_adds(&ldf, "__PROBE__");
        }
        sb_free(&lval);
        free(lld_cache_path);
      }
    }
  }

  /* Emit NUL-delimited output */
  emit_z("OK");
  emit_z(specs);
  emit_z(name);
  emit_z(outd);
  emit_z(sb_str(&o_dir));
  emit_z(sb_str(&ccv));
  emit_z(sb_str(&archf));
  emit_z(sb_str(&cf));
  emit_z(sb_str(&mf));
  emit_z(sb_str(&ldf));
  emit_z(lk);
  emit_z(sb_str(&lib_dir));
  emit_z(sb_str(&jv));
  emit_z(jh);
  emit_z(sb_str(&cls_dir));
  emit_z(dk);
  emit_z(sb_str(&client_path));
  emit_z(work_on ? "1" : "");
  emit_z(work64_on ? "1" : "");
  emit_z(lh);
  emit_z(k_hex);
  emit_z(sb_str(&target));
  emit_z(sb_str(&keyf));
  emit_z(rt_b);
  emit_z(rt_c);
  emit_z(need_build ? "1" : "0");
  emit_z(sb_str(&bt));
  char nlib_s[32];
  snprintf(nlib_s, sizeof(nlib_s), "%zu", lib_dirs.len);
  emit_z(nlib_s);
  for (size_t i = 0; i < lib_dirs.len; i++) {
    emit_z(lib_dirs.items[i]);
    emit_z(lib_hashes.items[i]);
  }
  fflush(stdout);

  /* Cleanup */
  sv_free(&lib_dirs); sv_free(&lib_hashes);
  sb_free(&ldf); sb_free(&bt); sb_free(&target); sb_free(&keyf);
  sb_free(&client_path); sb_free(&cls_dir); sb_free(&jv); sb_free(&lib_dir);
  sb_free(&cf); sb_free(&mf); sb_free(&archf); sb_free(&ccv);
  sb_free(&o_dir); sb_free(&cfg_path);
  free(cc_rp); free(cc_path);
  free(specs); free(outd); free(name);
  return 0;
}

/* =========================================================================
 * Mode: --probe-lld <CACHE> <LIB> <CCV> <TMPDIR> <LTO_ACTIVE>
 * ========================================================================= */

static int cmd_probe_lld(int argc, char **argv) {
  if (argc != 7) return 125;
  const char *cache = argv[2];
  const char *lib_dir = argv[3];
  const char *ccv = argv[4];
  const char *tmpdir = argv[5];
  int with_lto = (strcmp(argv[6], "1") == 0);

  const char *cc = env_nonempty("CC");
  if (cc) {
    const char *p = cc;
    while (*p == ' ' || *p == '\t') p++;
    if (!*p) cc = NULL;
  }
  if (!cc) cc = "cc";
  int cc_has_ws = (strchr(cc, ' ') != NULL || strchr(cc, '\t') != NULL);
  char *cc_path = cc_has_ws ? NULL : find_in_path(cc);
  char *cc_rp = cc_path ? realpath(cc_path, NULL) : NULL;
  int no_cache = env_nonempty("TLAC_NO_CACHE") != NULL;
  char cc_st[128] = "";
  int cc_cacheable = 0;
  if (!no_cache && cc_rp && stat_sig(cc_rp, cc_st, sizeof(cc_st)) == 0) {
    if (is_elf(cc_rp) || strncmp(cc_rp, "/nix/store/", 11) == 0) {
      cc_cacheable = 1;
    }
  }

  int ok = run_cc_lld_probe(cc, with_lto, tmpdir);
  const char *res = ok ? "-fuse-ld=lld" : "";

  if (cc_cacheable) {
    char lld_key[65];
    compute_lld_key(cc, cc_rp, cc_st, ccv, with_lto, lld_key);
    if (is_dir(lib_dir) && access(lib_dir, W_OK) == 0) {
      sbuf fdata;
      sb_init(&fdata);
      sb_adds(&fdata, lld_key); sb_addc(&fdata, '\n');
      sb_adds(&fdata, res); sb_addc(&fdata, '\n');
      char *lp = path_join(lib_dir, "lld");
      write_file_atomic(lp, sb_str(&fdata), fdata.len);
      free(lp);
      sb_free(&fdata);
    }
    if (is_dir(cache) && access(cache, W_OK) == 0) {
      char *cp = path_join(cache, "lld.cache");
      kv_cache_put(cp, lld_key, *res ? res : "NONE");
      free(cp);
    }
  }

  fputs(res, stdout);
  fputc('\n', stdout);
  fflush(stdout);
  free(cc_rp);
  free(cc_path);
  return 0;
}

/* =========================================================================
 * Mode: --snap <CACHE> <O> <SPECS> <C> <LH> [<LIB_DIR> <LIB_HASH>]...
 * ========================================================================= */

static int copy_tla_dir(const char *src_dir, const char *dst_dir) {
  svec fs;
  sv_init(&fs);
  list_dir_reg_sorted(src_dir, ".tla", &fs);
  int rc = 0;
  for (size_t i = 0; i < fs.len; i++) {
    char *s = path_join(src_dir, fs.items[i]);
    char *d = path_join(dst_dir, fs.items[i]);
    if (copy_file_follow(s, d) < 0) rc = -1;
    free(s); free(d);
    if (rc < 0) break;
  }
  sv_free(&fs);
  return rc;
}

static int cmd_snap(int argc, char **argv) {
  if (argc < 7 || ((argc - 7) % 2) != 0) return 125;
  const char *cache = argv[2];
  const char *o_dir = argv[3];
  const char *specs = argv[4];
  const char *cfg = argv[5];
  const char *lh = argv[6];
  int nlib = (argc - 7) / 2;
  int no_cache = env_nonempty("TLAC_NO_CACHE") != NULL;

  svec sfs;
  sv_init(&sfs);
  list_dir_reg_sorted(specs, ".tla", &sfs);

  sbuf cfg_name, cfg_src;
  sb_init(&cfg_name); sb_init(&cfg_src);
  sb_adds(&cfg_name, cfg); sb_adds(&cfg_name, ".cfg");
  sb_adds(&cfg_src, specs); sb_addc(&cfg_src, '/'); sb_adds(&cfg_src, sb_str(&cfg_name));

  sbuf snap, snap_lib, slib;
  sb_init(&snap); sb_init(&snap_lib); sb_init(&slib);
  svec snap_libs;
  sv_init(&snap_libs);
  int new_cache = 0;
  long pid = (long)getpid();

  int snap_ok = 1;
  if (!no_cache && is_dir(cache) && access(cache, W_OK) == 0) {
    for (int i = 0; i < nlib; i++) {
      const char *ldir = argv[7 + i * 2];
      const char *lhash = argv[7 + i * 2 + 1];
      sbuf sl;
      sb_init(&sl);
      sb_adds(&sl, cache); sb_adds(&sl, "/snaplib-"); sb_adds(&sl, lhash);
      if (!is_dir(sb_str(&sl))) {
        sbuf ltmp;
        sb_init(&ltmp);
        sb_adds(&ltmp, sb_str(&sl));
        char psuf[32];
        snprintf(psuf, sizeof(psuf), ".tmp%ld", pid);
        sb_adds(&ltmp, psuf);
        rm_rf(sb_str(&ltmp));
        int lok = 0;
        if (mkdir(sb_str(&ltmp), 0777) == 0) {
          if (copy_tla_dir(ldir, sb_str(&ltmp)) == 0) {
            if (rename(sb_str(&ltmp), sb_str(&sl)) == 0) {
              new_cache = 1;
              lok = 1;
            } else if (is_dir(sb_str(&sl))) {
              lok = 1;
            }
          }
          rm_rf(sb_str(&ltmp));
        }
        sb_free(&ltmp);
        if (!lok) { sb_free(&sl); snap_ok = 0; break; }
      } else {
        utimensat(AT_FDCWD, sb_str(&sl), NULL, 0);
      }
      sv_push(&snap_libs, sb_str(&sl));
      if (slib.len > 0) sb_addc(&slib, ':');
      sb_adds(&slib, sb_str(&sl));
      sb_free(&sl);
    }

    if (snap_ok) {
      /* Compute sk = sha256("cfg=<C>\nlib=<LH>\n" + sfs + $C.cfg)[:32] */
      sha256_ctx ctx;
      sha256_init(&ctx);
      sha256_update_str(&ctx, "cfg="); sha256_update_str(&ctx, cfg); sha256_update_str(&ctx, "\n");
      sha256_update_str(&ctx, "lib="); sha256_update_str(&ctx, lh); sha256_update_str(&ctx, "\n");
      for (size_t i = 0; i < sfs.len; i++) {
        sha256_update_str(&ctx, sfs.items[i]);
        sha256_update_str(&ctx, "\n");
        char *fp = path_join(specs, sfs.items[i]);
        int rc = sha256_update_file(&ctx, fp);
        free(fp);
        if (rc < 0) { snap_ok = 0; break; }
      }
      if (snap_ok) {
        if (!is_reg(sb_str(&cfg_src))) {
          snap_ok = 0;
        } else {
          sha256_update_str(&ctx, sb_str(&cfg_name));
          sha256_update_str(&ctx, "\n");
          if (sha256_update_file(&ctx, sb_str(&cfg_src)) < 0) snap_ok = 0;
        }
      }
      if (snap_ok) {
        char sk_full[65], sk[33];
        sha256_final_hex(&ctx, sk_full);
        memcpy(sk, sk_full, 32);
        sk[32] = 0;

        sb_adds(&snap, cache); sb_adds(&snap, "/snap-"); sb_adds(&snap, sk);
        char *snap_cfg = path_join(sb_str(&snap), sb_str(&cfg_name));
        if (!is_dir(sb_str(&snap)) || !is_reg(snap_cfg)) {
          sbuf tmp;
          sb_init(&tmp);
          sb_adds(&tmp, sb_str(&snap));
          char psuf[32];
          snprintf(psuf, sizeof(psuf), ".tmp%ld", pid);
          sb_adds(&tmp, psuf);
          rm_rf(sb_str(&tmp));
          int ok = (mkdir(sb_str(&tmp), 0777) == 0);
          for (size_t i = 0; ok && i < sfs.len; i++) {
            char *s = path_join(specs, sfs.items[i]);
            char *d = path_join(sb_str(&tmp), sfs.items[i]);
            if (copy_file_follow(s, d) < 0) ok = 0;
            free(s); free(d);
          }
          if (ok) {
            char *dcfg = path_join(sb_str(&tmp), sb_str(&cfg_name));
            if (copy_file_follow(sb_str(&cfg_src), dcfg) < 0) ok = 0;
            free(dcfg);
          }
          if (ok) {
            char *dlib = path_join(sb_str(&tmp), ".lib");
            sbuf libline;
            sb_init(&libline);
            sb_adds(&libline, sb_str(&slib)); sb_addc(&libline, '\n');
            int fd = open(dlib, O_WRONLY | O_CREAT | O_TRUNC, 0644);
            if (fd < 0 || write_all(fd, sb_str(&libline), libline.len) < 0) ok = 0;
            if (fd >= 0 && close(fd) < 0) ok = 0;
            sb_free(&libline);
            free(dlib);
          }
          if (ok) {
            if (rename(sb_str(&tmp), sb_str(&snap)) == 0) {
              new_cache = 1;
            } else if (!(is_dir(sb_str(&snap)) && is_reg(snap_cfg))) {
              ok = 0;
            }
          }
          rm_rf(sb_str(&tmp));
          sb_free(&tmp);
          if (!ok) snap_ok = 0;
        } else {
          utimensat(AT_FDCWD, sb_str(&snap), NULL, 0);
        }
        free(snap_cfg);
      }
      if (snap_ok) {
        char *dotlib = path_join(sb_str(&snap), ".lib");
        size_t dllen = 0;
        char *dldata = read_file_all(dotlib, &dllen);
        free(dotlib);
        if (!dldata) {
          snap_ok = 0;
        } else {
          while (dllen > 0 && (dldata[dllen - 1] == '\n' || dldata[dllen - 1] == '\r')) dldata[--dllen] = 0;
          sb_adds(&snap_lib, dldata);
          free(dldata);
        }
      }
    }
  } else {
    sb_adds(&snap, o_dir); sb_adds(&snap, "/snap");
    sbuf tmp, old;
    sb_init(&tmp); sb_init(&old);
    char psuf[32];
    snprintf(psuf, sizeof(psuf), ".tmp%ld", pid);
    sb_adds(&tmp, sb_str(&snap)); sb_adds(&tmp, psuf);
    snprintf(psuf, sizeof(psuf), ".old%ld", pid);
    sb_adds(&old, sb_str(&snap)); sb_adds(&old, psuf);
    rm_rf(sb_str(&tmp));
    int ok = (mkdir_p(sb_str(&tmp)) == 0);
    for (size_t i = 0; ok && i < sfs.len; i++) {
      char *s = path_join(specs, sfs.items[i]);
      char *d = path_join(sb_str(&tmp), sfs.items[i]);
      if (copy_file_follow(s, d) < 0) ok = 0;
      free(s); free(d);
    }
    if (ok) {
      char *dcfg = path_join(sb_str(&tmp), sb_str(&cfg_name));
      if (copy_file_follow(sb_str(&cfg_src), dcfg) < 0) ok = 0;
      free(dcfg);
    }
    for (int i = 0; ok && i < nlib; i++) {
      const char *ldir = argv[7 + i * 2];
      char sub[32];
      snprintf(sub, sizeof(sub), "lib-%d", i);
      char *ldst = path_join(sb_str(&tmp), sub);
      if (mkdir(ldst, 0777) < 0 || copy_tla_dir(ldir, ldst) < 0) ok = 0;
      free(ldst);
      if (slib.len > 0) sb_addc(&slib, ':');
      sb_adds(&slib, sb_str(&snap)); sb_addc(&slib, '/'); sb_adds(&slib, sub);
    }
    if (ok) {
      char *dlib = path_join(sb_str(&tmp), ".lib");
      sbuf libline;
      sb_init(&libline);
      sb_adds(&libline, sb_str(&slib)); sb_addc(&libline, '\n');
      int fd = open(dlib, O_WRONLY | O_CREAT | O_TRUNC, 0644);
      if (fd < 0 || write_all(fd, sb_str(&libline), libline.len) < 0) ok = 0;
      if (fd >= 0 && close(fd) < 0) ok = 0;
      sb_free(&libline);
      free(dlib);
    }
    if (ok) {
      rm_rf(sb_str(&old));
      int moved_old = (rename(sb_str(&snap), sb_str(&old)) == 0);
      if (!moved_old && errno != ENOENT) {
        ok = 0;
      } else if (rename(sb_str(&tmp), sb_str(&snap)) < 0) {
        if (moved_old) (void)rename(sb_str(&old), sb_str(&snap));
        ok = 0;
      } else if (moved_old) {
        rm_rf(sb_str(&old));
      }
    }
    if (!ok) {
      rm_rf(sb_str(&tmp));
      snap_ok = 0;
    }
    sb_free(&tmp); sb_free(&old);
    sb_adds(&snap_lib, sb_str(&slib));
  }

  if (!snap_ok) {
    sv_free(&snap_libs);
    sb_free(&snap); sb_free(&snap_lib); sb_free(&slib);
    sb_free(&cfg_name); sb_free(&cfg_src);
    sv_free(&sfs);
    return 1;
  }

  emit_z("OK");
  emit_z(sb_str(&snap));
  emit_z(sb_str(&snap_lib));
  emit_z(new_cache ? "1" : "0");
  char nsl[32];
  snprintf(nsl, sizeof(nsl), "%zu", snap_libs.len);
  emit_z(nsl);
  for (size_t i = 0; i < snap_libs.len; i++) emit_z(snap_libs.items[i]);
  fflush(stdout);

  sv_free(&snap_libs);
  sb_free(&snap); sb_free(&snap_lib); sb_free(&slib);
  sb_free(&cfg_name); sb_free(&cfg_src);
  sv_free(&sfs);
  return 0;
}

/* =========================================================================
 * Daemon client & --replay (original protocol)
 * ========================================================================= */

static void ensure_dir0700(const char *path) {
  const char *slash = strrchr(path, '/');
  if (!slash || slash == path) return;
  size_t n = (size_t)(slash - path);
  char *dir = (char *)malloc(n + 1);
  if (!dir) return;
  memcpy(dir, path, n);
  dir[n] = 0;
  mkdir(dir, 0700);
  chmod(dir, 0700);
  free(dir);
}

static void sleep_ms(int ms) {
  struct timespec ts = { ms / 1000, (long)(ms % 1000) * 1000000L };
  nanosleep(&ts, NULL);
}

static int try_connect(const char *path) {
  struct sockaddr_un sa;
  memset(&sa, 0, sizeof(sa));
  sa.sun_family = AF_UNIX;
  if (strlen(path) >= sizeof(sa.sun_path)) return -1;
  strcpy(sa.sun_path, path);
  for (int tries = 0; tries < 200; tries++) {
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) return -1;
    if (connect(fd, (struct sockaddr *)&sa, sizeof(sa)) == 0) return fd;
    int e = errno;
    close(fd);
    if (e == EINTR) continue;
    if (e == EAGAIN) { sleep_ms(5); continue; }
    return -1;
  }
  return -1;
}

static void close_extra_fds(void) {
#if defined(__linux__) && defined(SYS_close_range)
  if (syscall(SYS_close_range, 3u, ~0u, 0u) == 0) return;
#endif
  long mx = sysconf(_SC_OPEN_MAX);
  if (mx < 0 || mx > 65536) mx = 65536;
  for (int fd = 3; fd < (int)mx; fd++) close(fd);
}

#ifdef __linux__
static uint64_t parse_cgroup_mem_file(const char *path) {
  FILE *fp = fopen(path, "r");
  if (!fp) return 0;
  char line[64];
  int ok = fgets(line, sizeof(line), fp) != NULL;
  fclose(fp);
  if (!ok || line[0] < '0' || line[0] > '9') return 0;
  errno = 0;
  char *end = NULL;
  unsigned long long bytes = strtoull(line, &end, 10);
  if (errno == 0 && end && end != line && (*end == '\0' || *end == '\n' || *end == '\r' || *end == ' ')
      && bytes >= (64ull << 20) && bytes < (1ull << 50)) {
    return (uint64_t)(bytes >> 20);
  }
  return 0;
}

static void walk_cgroup_mem(const char *root, const char *rel_in, const char *leaf, uint64_t *best) {
  if (!rel_in || rel_in[0] != '/') return;
  char rel[PATH_MAX];
  int rl = snprintf(rel, sizeof(rel), "%s", rel_in);
  if (rl <= 0 || rl >= (int)sizeof(rel)) return;
  size_t len = (size_t)rl;
  for (;;) {
    char p[PATH_MAX];
    int n = snprintf(p, sizeof(p), "%s%s/%s", root, (len == 1 && rel[0] == '/') ? "" : rel, leaf);
    if (n > 0 && n < (int)sizeof(p)) {
      uint64_t mb = parse_cgroup_mem_file(p);
      if (mb && (!*best || mb < *best)) *best = mb;
    }
    if (len <= 1) break;
    char *sl = strrchr(rel, '/');
    if (!sl) break;
    if (sl == rel) { rel[1] = 0; len = 1; }
    else { *sl = 0; len = (size_t)(sl - rel); }
  }
}
#endif

static uint64_t read_cgroup_mem_mb(void) {
#ifdef __linux__
  uint64_t best = 0;
  int saw_v2 = 0, saw_v1 = 0;
  FILE *cg = fopen("/proc/self/cgroup", "r");
  if (cg) {
    char line[PATH_MAX];
    while (fgets(line, sizeof(line), cg)) {
      size_t len = strlen(line);
      if (len > 0 && line[len - 1] != '\n' && !feof(cg)) {
        int ch;
        while ((ch = fgetc(cg)) != EOF && ch != '\n') {}
        continue;
      }
      while (len > 0 && (line[len - 1] == '\n' || line[len - 1] == '\r')) line[--len] = 0;
      if (strncmp(line, "0::", 3) == 0) {
        saw_v2 = 1;
        walk_cgroup_mem("/sys/fs/cgroup", line + 3, "memory.max", &best);
      } else {
        char *c1 = strchr(line, ':');
        char *c2 = c1 ? strchr(c1 + 1, ':') : NULL;
        if (c2) {
          /* Check if "memory" is one of the comma-separated controllers */
          const char *s = c1 + 1;
          while (s < c2) {
            const char *comma = memchr(s, ',', (size_t)(c2 - s));
            size_t clen = comma ? (size_t)(comma - s) : (size_t)(c2 - s);
            if (clen == 6 && memcmp(s, "memory", 6) == 0) {
              saw_v1 = 1;
              walk_cgroup_mem("/sys/fs/cgroup/memory", c2 + 1, "memory.limit_in_bytes", &best);
              break;
            }
            if (!comma) break;
            s = comma + 1;
          }
        }
      }
    }
    fclose(cg);
  }
  if (!saw_v2) {
    uint64_t mb = parse_cgroup_mem_file("/sys/fs/cgroup/memory.max");
    if (mb && (!best || mb < best)) best = mb;
  }
  if (!saw_v1) {
    uint64_t mb = parse_cgroup_mem_file("/sys/fs/cgroup/memory/memory.limit_in_bytes");
    if (mb && (!best || mb < best)) best = mb;
  }
  return best;
#endif
  return 0;
}

static void daemon_mem_flags(char *xmx, size_t xmx_cap, char *min_meta, size_t min_meta_cap, char *max_meta, size_t max_meta_cap) {
  uint64_t xmx_mb = 0;
  const char *env = getenv("TLAC_DAEMON_XMX");
  if (env && env[0]) {
    errno = 0;
    char *end = NULL;
    unsigned long long n = strtoull(env, &end, 10);
    if (errno == 0 && end && end != env && env[0] >= '0' && env[0] <= '9' && end[0] != 0 && end[1] == 0) {
      uint64_t mb = 0;
      if (end[0] == 'm' || end[0] == 'M') mb = n;
      else if (end[0] == 'g' || end[0] == 'G') mb = (n <= 512ull) ? n * 1024ull : 0;
      else if (end[0] == 'k' || end[0] == 'K') mb = n / 1024ull;
      if (mb >= 256ull && mb <= 524288ull) {
        snprintf(xmx, xmx_cap, "-Xmx%llum", (unsigned long long)mb);
        xmx_mb = mb;
      }
    }
    if (!xmx_mb) {
      fprintf(stderr, "tlac: ignoring invalid TLAC_DAEMON_XMX='%s' (expected 256m..512g)\n", env);
    }
  }
  if (!xmx_mb) {
    uint64_t total_mb = 0;
#ifdef _SC_PHYS_PAGES
    long pages = sysconf(_SC_PHYS_PAGES);
    long psize = sysconf(_SC_PAGESIZE);
    if (pages > 0 && psize > 0) {
      uint64_t p = (uint64_t)pages, s = (uint64_t)psize;
      total_mb = (s >= 1024ull) ? ((p / 1024ull) * (s / 1024ull) + ((p % 1024ull) * (s / 1024ull)) / 1024ull)
                                : ((p / 1024ull) * s / 1024ull);
    }
#endif
    uint64_t cg_mb = read_cgroup_mem_mb();
    if (cg_mb && (!total_mb || cg_mb < total_mb)) total_mb = cg_mb;
    if (!total_mb) {
      xmx_mb = 2048ull;
    } else if (total_mb < 1024ull) {
      xmx_mb = total_mb / 2ull;
      if (xmx_mb < 64ull) xmx_mb = 64ull;
    } else if (total_mb < 8192ull) {
      xmx_mb = total_mb / 4ull;
      if (xmx_mb < 512ull) xmx_mb = 512ull;
    } else {
      xmx_mb = total_mb / 8ull;
      if (xmx_mb < 2048ull) xmx_mb = 2048ull;
      if (xmx_mb > 16384ull) xmx_mb = 16384ull;
    }
    snprintf(xmx, xmx_cap, "-Xmx%llum", (unsigned long long)xmx_mb);
  }
  uint64_t max_meta_mb = xmx_mb > 2048ull ? 1024ull : xmx_mb >= 512ull ? 512ull : (xmx_mb / 2ull < 64ull ? 64ull : xmx_mb / 2ull);
  uint64_t min_meta_mb = max_meta_mb < 128ull ? max_meta_mb : 128ull;
  snprintf(min_meta, min_meta_cap, "-XX:MetaspaceSize=%llum", (unsigned long long)min_meta_mb);
  snprintf(max_meta, max_meta_cap, "-XX:MaxMetaspaceSize=%llum", (unsigned long long)max_meta_mb);
}

static int spawn_daemon(const char *sock, const char *stddir, const char *idle, const char *cp) {
  char xmx[32], min_meta[40], max_meta[40];
  daemon_mem_flags(xmx, sizeof(xmx), min_meta, sizeof(min_meta), max_meta, sizeof(max_meta));
  pid_t p = fork();
  if (p < 0) return -1;
  if (p == 0) {
    if (setsid() < 0) _exit(127);
    pid_t p2 = fork();
    if (p2 < 0) _exit(127);
    if (p2 > 0) _exit(0);
    int devnull = open("/dev/null", O_RDWR);
    if (devnull >= 0) {
      dup2(devnull, 0);
      dup2(devnull, 1);
      dup2(devnull, 2);
      if (devnull > 2) close(devnull);
    }
    close_extra_fds();
    unsetenv("TLAC_DAEMON_XMX");
    unsetenv("TLAC_NOFAST");
    unsetenv("TLAC_NO_SHARD");
    unsetenv("TLAC_MAX");
    unsetenv("TLAC_WORK_CYCLE");
    unsetenv("TLAC_WORK_MACRO");
    unsetenv("TLAC_WORK_ACTION");
    unsetenv("TLAC_DEBUG");
    unsetenv("TLA_LIBRARY");
    execlp("java", "java", xmx, min_meta, max_meta,
           "-XX:-OmitStackTraceInFastThrow", "-XX:SoftRefLRUPolicyMSPerMB=0", "-Xss16m",
           "-cp", cp, "TlacDaemon", sock, stddir, idle, (char *)NULL);
    _exit(127);
  }
  int st = 0;
  while (waitpid(p, &st, 0) < 0 && errno == EINTR) {}
  return 0;
}

static int exec_replay_java(const char *cp, const char *spec, const char *mod, const char *cfg, const char *std, const char *lib) {
  execlp("java", "java", "-Xss16m", "-cp", cp, "TlacReplay", spec, mod, cfg, std, lib, (char *)NULL);
  return 125;
}

static char *read_stdin_all(void) {
  size_t cap = 4096, len = 0;
  char *buf = (char *)malloc(cap);
  if (!buf) return NULL;
  for (;;) {
    if (len + 4096 > cap) {
      if (cap >= (64u << 20)) { free(buf); return NULL; }
      char *nb = (char *)realloc(buf, cap *= 2);
      if (!nb) { free(buf); return NULL; }
      buf = nb;
    }
    ssize_t r = read(0, buf + len, cap - len - 1);
    if (r < 0) { if (errno == EINTR) continue; free(buf); return NULL; }
    if (r == 0) break;
    for (ssize_t i = 0; i < r; i++) if (buf[len + (size_t)i] == 0) buf[len + (size_t)i] = ' ';
    len += (size_t)r;
  }
  buf[len] = 0;
  return buf;
}

static int connect_or_spawn(const char *sock, const char *lock, const char *stddir, const char *idle, const char *cp) {
  ensure_dir0700(sock); ensure_dir0700(lock);
  int fd = try_connect(sock);
  if (fd >= 0) return fd;
  int lfd = open(lock, O_CREAT | O_RDWR | O_CLOEXEC, 0600);
  if (lfd < 0) return -1;
  while (flock(lfd, LOCK_EX) < 0) if (errno != EINTR) { close(lfd); return -1; }
  fd = try_connect(sock);
  if (fd < 0) {
    unlink(sock);
    if (spawn_daemon(sock, stddir, idle, cp) == 0)
      for (int i = 0; i < 1000 && (fd = try_connect(sock)) < 0; i++) sleep_ms(5);
  }
  flock(lfd, LOCK_UN); close(lfd);
  return fd;
}

static int copy_stream(int fd, int out_fd, uint32_t len) {
  if (len > (1u << 26)) return -1;
  if (!len) return 0;
  uint8_t *b = (uint8_t *)malloc(len);
  if (!b || read_all(fd, b, len) < 0) { free(b); return -1; }
  write_all(out_fd, b, len);
  free(b);
  return 0;
}

/* =========================================================================
 * Modes: --hash-shards & --build-shards
 *   --hash-shards <manifest_path> <mf_flags>
 *   --build-shards
 *     argv[2]  = manifest_path
 *     argv[3]  = target_path
 *     argv[4]  = mode ("bin" | "fuzz_lib")
 *     argv[5]  = cache_dir
 *     argv[6]  = ccv (may be empty -> probed)
 *     argv[7]  = mf_flags
 *     argv[8]  = rt_dir
 *     argv[9]  = ldf_flags
 *     argv[10] = to_path (may be empty or "-")
 *     argv[11] = bo_or_fo_path (may be empty or "-")
 *     argv[12] = log_path (may be empty or "-" -> stderr)
 *     argv[13] = jobs ("0" -> min(nproc, 12))
 * ========================================================================= */

static volatile sig_atomic_t g_shard_sig = 0;
static int g_sig_pipe[2] = { -1, -1 };

static void shard_sig_handler(int sig) {
  int saved = errno;
  if (sig != SIGCHLD && g_shard_sig == 0) {
    g_shard_sig = sig;
  }
  if (g_sig_pipe[1] >= 0) {
    unsigned char b = (unsigned char)(sig & 0xff);
    ssize_t w = write(g_sig_pipe[1], &b, 1);
    (void)w;
  }
  errno = saved;
}

static int setup_sig_pipe(void) {
  if (pipe(g_sig_pipe) < 0) {
    g_sig_pipe[0] = g_sig_pipe[1] = -1;
    return -1;
  }
  for (int i = 0; i < 2; i++) {
    int fl = fcntl(g_sig_pipe[i], F_GETFL, 0);
    if (fl >= 0) (void)fcntl(g_sig_pipe[i], F_SETFL, fl | O_NONBLOCK);
    int fdfl = fcntl(g_sig_pipe[i], F_GETFD, 0);
    if (fdfl >= 0) (void)fcntl(g_sig_pipe[i], F_SETFD, fdfl | FD_CLOEXEC);
  }
  return 0;
}

static void drain_sig_pipe(void) {
  if (g_sig_pipe[0] < 0) return;
  unsigned char buf[64];
  for (;;) {
    ssize_t r = read(g_sig_pipe[0], buf, sizeof(buf));
    if (r <= 0) break;
  }
}

static void teardown_sig_pipe(void) {
  signal(SIGINT, SIG_DFL);
  signal(SIGTERM, SIG_DFL);
  signal(SIGHUP, SIG_DFL);
  signal(SIGCHLD, SIG_DFL);
  if (g_sig_pipe[0] >= 0) { close(g_sig_pipe[0]); g_sig_pipe[0] = -1; }
  if (g_sig_pipe[1] >= 0) { close(g_sig_pipe[1]); g_sig_pipe[1] = -1; }
}

static int valid_rel_filename(const char *name) {
  if (!name || !*name) return 0;
  if (name[0] == '-') return 0;
  if (strcmp(name, ".") == 0 || strcmp(name, "..") == 0) return 0;
  if (strstr(name, "..") != NULL) return 0;
  for (const char *p = name; *p; p++) {
    if (*p == '/' || *p == '\\') return 0;
  }
  return 1;
}

static char *dirname_of(const char *path) {
  const char *sl = strrchr(path, '/');
  if (!sl) return xstrdup(".");
  if (sl == path) return xstrdup("/");
  size_t n = (size_t)(sl - path);
  char *d = (char *)malloc(n + 1);
  if (!d) _exit(126);
  memcpy(d, path, n);
  d[n] = 0;
  return d;
}

static void sha256_update_field(sha256_ctx *ctx, const char *tag, const char *val) {
  sha256_update_str(ctx, tag);
  sha256_update(ctx, "=", 1);
  if (val && *val) sha256_update(ctx, val, strlen(val));
  sha256_update(ctx, "\0", 1);
}

static int sha256_update_file_framed(sha256_ctx *ctx, const char *path) {
  int fd = open(path, O_RDONLY);
  if (fd < 0) return -1;
  uint8_t buf[65536];
  uint64_t total = 0;
  for (;;) {
    ssize_t r = read(fd, buf, sizeof(buf));
    if (r < 0) {
      if (errno == EINTR) continue;
      close(fd);
      return -1;
    }
    if (r == 0) break;
    sha256_update(ctx, buf, (size_t)r);
    total += (uint64_t)r;
  }
  close(fd);
  char lbuf[40];
  int n = snprintf(lbuf, sizeof(lbuf), "%llu", (unsigned long long)total);
  sha256_update(ctx, "\0LEN:", 5);
  if (n > 0) sha256_update(ctx, lbuf, (size_t)n);
  sha256_update(ctx, "\0", 1);
  return 0;
}

/* Check whether a compiler flag string defines macro via -DMACRO[=...] or -D MACRO[=...]. */
static int flags_define_macro(const char *s, const char *macro) {
  if (!s || !*s || !macro || !*macro) return 0;
  size_t mlen = strlen(macro);
  const char *p = s;
  int prev_bare_d = 0;
  while (*p) {
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
    if (!*p) break;
    const char *q = p;
    while (*q && *q != ' ' && *q != '\t' && *q != '\n' && *q != '\r') q++;
    size_t tlen = (size_t)(q - p);
    if (prev_bare_d) {
      if (tlen >= mlen && memcmp(p, macro, mlen) == 0 && (tlen == mlen || p[mlen] == '=')) {
        return 1;
      }
      prev_bare_d = 0;
    } else if (tlen == 2 && p[0] == '-' && p[1] == 'D') {
      prev_bare_d = 1;
    } else if (tlen >= 2 + mlen && p[0] == '-' && p[1] == 'D' &&
               memcmp(p + 2, macro, mlen) == 0 &&
               (tlen == 2 + mlen || p[2 + mlen] == '=')) {
      return 1;
    }
    p = q;
  }
  return 0;
}

static int compute_need_sites(int is_fuzz_lib, const char *mf_flags, const char *mflags_raw) {
  if (is_fuzz_lib) return 1;
  if (env_nonempty("TLAC_COUNT") || env_nonempty("TLAC_FUZZ_LIB") || env_nonempty("TLAC_LIB_ONLY")) {
    return 1;
  }
  const char *sources[4] = {
    mf_flags,
    mflags_raw,
    getenv("CFLAGS"),
    getenv("NIX_CFLAGS_COMPILE")
  };
  for (int i = 0; i < 4; i++) {
    if (flags_define_macro(sources[i], "TLAC_COUNT") ||
        flags_define_macro(sources[i], "TLAC_FUZZ")) {
      return 1;
    }
  }
  return 0;
}

/* Create path with exact content once, never modifying mtime/inode of an existing valid copy.
 * If an existing copy is truncated/corrupt (size != len or non-regular), heal it atomically. */
static int ensure_file_once(const char *path, const void *data, size_t len, long pid) {
  struct stat st;
  if (stat(path, &st) == 0 && S_ISREG(st.st_mode) && (size_t)st.st_size == len) {
    return 0;
  }
  size_t pl = strlen(path);
  char *tmp = (char *)malloc(pl + 32);
  if (!tmp) return -1;
  snprintf(tmp, pl + 32, "%s.tmp.%ld", path, pid);
  int fd = open(tmp, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  if (fd < 0) { free(tmp); return -1; }
  int ok = write_all(fd, data, len);
  if (close(fd) < 0) ok = -1;
  if (ok == 0) {
    if (link(tmp, path) == 0) {
      unlink(tmp);
    } else if (errno == EEXIST) {
      if (stat(path, &st) == 0 && S_ISREG(st.st_mode) && (size_t)st.st_size == len) {
        unlink(tmp);
      } else if (rename(tmp, path) < 0) {
        unlink(tmp);
        if (!(stat(path, &st) == 0 && S_ISREG(st.st_mode) && (size_t)st.st_size == len)) ok = -1;
      }
    } else {
      if (rename(tmp, path) < 0) {
        unlink(tmp);
        if (!(stat(path, &st) == 0 && S_ISREG(st.st_mode) && (size_t)st.st_size == len)) ok = -1;
      }
    }
  } else {
    unlink(tmp);
  }
  free(tmp);
  return ok;
}

static void log_msg_to(const char *log_path, const char *msg) {
  if (!msg || !*msg) return;
  size_t len = strlen(msg);
  (void)write_all(2, msg, len);
  if (msg[len - 1] != '\n') (void)write_all(2, "\n", 1);
  if (log_path && *log_path && strcmp(log_path, "-") != 0) {
    int fd = open(log_path, O_WRONLY | O_CREAT | O_APPEND, 0644);
    if (fd >= 0) {
      (void)write_all(fd, msg, len);
      if (msg[len - 1] != '\n') (void)write_all(fd, "\n", 1);
      close(fd);
    }
  }
}

static void append_file_to_log(const char *src_path, const char *log_path) {
  int in = open(src_path, O_RDONLY);
  if (in < 0) return;
  int out = 2;
  int close_out = 0;
  if (log_path && *log_path && strcmp(log_path, "-") != 0) {
    int fd = open(log_path, O_WRONLY | O_CREAT | O_APPEND, 0644);
    if (fd >= 0) { out = fd; close_out = 1; }
  }
  uint8_t buf[16384];
  for (;;) {
    ssize_t r = read(in, buf, sizeof(buf));
    if (r < 0) { if (errno == EINTR) continue; break; }
    if (r == 0) break;
    (void)write_all(out, buf, (size_t)r);
  }
  close(in);
  if (close_out) close(out);
}

static int parse_shard_manifest(const char *manifest_path, const char *log_path,
                                char **raw_out, size_t *raw_len_out,
                                sbuf *mflags_raw, svec *mflags_vec,
                                char **header_name_out, svec *shard_names) {
  size_t mlen = 0;
  char *mdata = read_file_all(manifest_path, &mlen);
  if (!mdata) {
    if (log_path) log_msg_to(log_path, "build-shards: cannot read manifest");
    return -1;
  }
  if (memchr(mdata, 0, mlen) != NULL) {
    free(mdata);
    if (log_path) log_msg_to(log_path, "build-shards: embedded NUL byte in manifest");
    return -1;
  }
  int line_no = 0;
  int seen_flags = 0;
  char *hdr = NULL;
  char *p = mdata;
  while (*p) {
    char *nl = strchr(p, '\n');
    size_t llen = nl ? (size_t)(nl - p) : strlen(p);
    while (llen > 0 && p[llen - 1] == '\r') llen--;
    char saved = p[llen];
    p[llen] = 0;
    line_no++;
    if (line_no == 1) {
      if (strcmp(p, "SHARD_V1") != 0) {
        p[llen] = saved;
        free(hdr); free(mdata);
        if (log_path) log_msg_to(log_path, "build-shards: invalid manifest header (expected SHARD_V1)");
        return -1;
      }
    } else if (llen > 0) {
      if (strncmp(p, "FLAGS=", 6) == 0) {
        if (seen_flags) {
          p[llen] = saved;
          free(hdr); free(mdata);
          if (log_path) log_msg_to(log_path, "build-shards: duplicate FLAGS= line in manifest");
          return -1;
        }
        seen_flags = 1;
        if (mflags_raw) sb_adds(mflags_raw, p + 6);
        svec tmpv;
        sv_init(&tmpv);
        split_words_into(p + 6, &tmpv);
        int bad_tok = 0;
        for (size_t i = 0; i < tmpv.len; i++) {
          const char *tok = tmpv.items[i];
          if (!(tok[0] == '-' && tok[1] == 'D' && tok[2] != 0)) {
            bad_tok = 1;
            break;
          }
          if (mflags_vec) sv_push(mflags_vec, tok);
        }
        sv_free(&tmpv);
        if (bad_tok) {
          p[llen] = saved;
          free(hdr); free(mdata);
          if (log_path) log_msg_to(log_path, "build-shards: invalid token in manifest FLAGS=");
          return -1;
        }
      } else if (strncmp(p, "HEADER=", 7) == 0) {
        const char *hn = p + 7;
        if (hdr || !valid_rel_filename(hn)) {
          p[llen] = saved;
          free(hdr); free(mdata);
          if (log_path) log_msg_to(log_path, "build-shards: invalid or duplicate HEADER= in manifest");
          return -1;
        }
        hdr = xstrdup(hn);
      } else if (strncmp(p, "SHARD=", 6) == 0) {
        const char *sn = p + 6;
        if (!valid_rel_filename(sn)) {
          p[llen] = saved;
          free(hdr); free(mdata);
          if (log_path) log_msg_to(log_path, "build-shards: invalid SHARD= filename in manifest");
          return -1;
        }
        for (size_t i = 0; i < shard_names->len; i++) {
          if (strcmp(shard_names->items[i], sn) == 0) {
            p[llen] = saved;
            free(hdr); free(mdata);
            if (log_path) log_msg_to(log_path, "build-shards: duplicate SHARD= filename in manifest");
            return -1;
          }
        }
        sv_push(shard_names, sn);
      } else {
        p[llen] = saved;
        free(hdr); free(mdata);
        if (log_path) log_msg_to(log_path, "build-shards: unknown directive in manifest");
        return -1;
      }
    }
    p[llen] = saved;
    if (!nl) break;
    p = nl + 1;
  }
  if (!hdr || shard_names->len == 0) {
    free(hdr); free(mdata);
    if (log_path) log_msg_to(log_path, "build-shards: manifest missing HEADER or SHARD entries");
    return -1;
  }
  *header_name_out = hdr;
  if (raw_out) *raw_out = mdata;
  else free(mdata);
  if (raw_len_out) *raw_len_out = mlen;
  return 0;
}

static int cmd_hash_shards(int argc, char **argv) {
  if (argc != 4) return 125;
  const char *manifest_path = argv[2];
  const char *mf_flags = argv[3];

  char *shard_dir = dirname_of(manifest_path);
  char *mdata = NULL;
  size_t mlen = 0;
  char *header_name = NULL;
  sbuf mflags_raw;
  sb_init(&mflags_raw);
  svec shard_names;
  sv_init(&shard_names);

  int rc = 1;
  if (parse_shard_manifest(manifest_path, NULL, &mdata, &mlen, &mflags_raw, NULL, &header_name, &shard_names) < 0) {
    goto done;
  }

  sha256_ctx ctx;
  sha256_init(&ctx);
  sha256_update_str(&ctx, "shhash-v1|");
  sha256_update(&ctx, "\0M:", 3);
  sha256_update(&ctx, mdata, mlen);
  {
    char lbuf[40];
    int n = snprintf(lbuf, sizeof(lbuf), "%zu", mlen);
    sha256_update(&ctx, "\0LEN:", 5);
    if (n > 0) sha256_update(&ctx, lbuf, (size_t)n);
    sha256_update(&ctx, "\0", 1);
  }

  sha256_update(&ctx, "\0H:", 3);
  sha256_update_str(&ctx, header_name);
  sha256_update(&ctx, "\0", 1);
  {
    char *hp = path_join(shard_dir, header_name);
    int frc = sha256_update_file_framed(&ctx, hp);
    free(hp);
    if (frc < 0) goto done;
  }

  for (size_t i = 0; i < shard_names.len; i++) {
    sha256_update(&ctx, "\0S:", 3);
    sha256_update_str(&ctx, shard_names.items[i]);
    sha256_update(&ctx, "\0", 1);
    char *sp = path_join(shard_dir, shard_names.items[i]);
    int frc = sha256_update_file_framed(&ctx, sp);
    free(sp);
    if (frc < 0) goto done;
  }

  int need_sites = compute_need_sites(0, mf_flags, sb_str(&mflags_raw));
  if (need_sites) {
    char *sites_path = path_join(shard_dir, "sites.h");
    if (is_reg(sites_path)) {
      sha256_update(&ctx, "\0SITES:1\0", 9);
      int frc = sha256_update_file_framed(&ctx, sites_path);
      free(sites_path);
      if (frc < 0) goto done;
    } else {
      free(sites_path);
      sha256_update(&ctx, "\0SITES:absent\0", 14);
    }
  } else {
    sha256_update(&ctx, "\0SITES:0\0", 9);
  }

  char hex[65];
  sha256_final_hex(&ctx, hex);
  fputs(hex, stdout);
  fputc('\n', stdout);
  fflush(stdout);
  rc = 0;

done:
  free(mdata);
  free(header_name);
  free(shard_dir);
  sb_free(&mflags_raw);
  sv_free(&shard_names);
  return rc;
}

static void unlink_tracked_tmps(const svec *tmps) {
  for (size_t i = 0; i < tmps->len; i++) {
    unlink(tmps->items[i]);
  }
}

static pid_t spawn_pg_cmd(char *const argv[], const char *out_log_path) {
  pid_t pid = fork();
  if (pid < 0) return -1;
  if (pid == 0) {
    (void)setpgid(0, 0);
    signal(SIGINT, SIG_DFL);
    signal(SIGTERM, SIG_DFL);
    signal(SIGHUP, SIG_DFL);
    signal(SIGCHLD, SIG_DFL);
    signal(SIGPIPE, SIG_DFL);
    if (g_sig_pipe[0] >= 0) close(g_sig_pipe[0]);
    if (g_sig_pipe[1] >= 0) close(g_sig_pipe[1]);
    int dn = open("/dev/null", O_RDONLY);
    if (dn >= 0) { dup2(dn, 0); if (dn > 2) close(dn); }
    int out_fd = -1;
    if (out_log_path && *out_log_path) {
      out_fd = open(out_log_path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    }
    if (out_fd < 0) out_fd = open("/dev/null", O_WRONLY);
    if (out_fd >= 0) {
      dup2(out_fd, 1);
      dup2(out_fd, 2);
      if (out_fd > 2) close(out_fd);
    }
    execvp(argv[0], argv);
    _exit(127);
  }
  (void)setpgid(pid, pid);
  return pid;
}

/* Race-free wait for child exit or termination signal via self-pipe + poll().
 * Returns >0 (reaped child PID), -2 (interrupted by g_shard_sig), or -1 (error/ECHILD). */
static pid_t wait_child_or_sig(pid_t target_pid, int *st_out) {
  for (;;) {
    if (g_shard_sig) return (pid_t)-2;
    pid_t r = waitpid(target_pid, st_out, WNOHANG);
    if (r > 0) return r;
    if (r < 0) {
      if (errno == EINTR) continue;
      return (pid_t)-1;
    }
    if (g_shard_sig) return (pid_t)-2;
    if (g_sig_pipe[0] >= 0) {
      struct pollfd pfd;
      pfd.fd = g_sig_pipe[0];
      pfd.events = POLLIN;
      pfd.revents = 0;
      int pr = poll(&pfd, 1, 50);
      if (pr > 0) drain_sig_pipe();
    } else {
      sleep_ms(5);
    }
  }
}

/* Kill and reap process groups cleanly without PID/PGID reuse or grandchild escape:
 * Keep group leaders unreaped (waitid WNOWAIT) during SIGTERM grace window, then
 * unconditionally SIGKILL every pinned PGID before final waitpid() reaping. */
static void kill_and_reap_pgs(pid_t *pids, size_t n) {
  int any = 0;
  for (size_t i = 0; i < n; i++) {
    if (pids[i] > 0) {
      (void)kill(-pids[i], SIGTERM);
      any = 1;
    }
  }
  if (!any) return;
  for (int t = 0; t < 25; t++) {
    int leader_alive = 0;
    for (size_t i = 0; i < n; i++) {
      if (pids[i] <= 0) continue;
      siginfo_t si;
      memset(&si, 0, sizeof(si));
      int wr = waitid(P_PID, (id_t)pids[i], &si, WEXITED | WNOHANG | WNOWAIT);
      if (wr == 0 && si.si_pid == pids[i]) {
        /* Leader exited (still pinned as zombie so PGID cannot be reused) */
      } else if (wr < 0 && errno == ECHILD) {
        pids[i] = 0;
      } else {
        leader_alive = 1;
      }
    }
    if (!leader_alive) break;
    sleep_ms(10);
  }
  /* Always SIGKILL every pinned PGID to terminate any SIGTERM-ignoring grandchildren */
  for (size_t i = 0; i < n; i++) {
    if (pids[i] > 0) {
      (void)kill(-pids[i], SIGKILL);
    }
  }
  for (size_t i = 0; i < n; i++) {
    if (pids[i] > 0) {
      int st = 0;
      while (waitpid(pids[i], &st, 0) < 0 && errno == EINTR) {}
      pids[i] = 0;
    }
  }
}

static int run_pg_cmd_wait(char *const argv[], const char *out_log_path, int *sig_out) {
  *sig_out = 0;
  if (g_shard_sig) { *sig_out = (int)g_shard_sig; return -1; }
  pid_t pid = spawn_pg_cmd(argv, out_log_path);
  if (pid < 0) return -1;
  int st = 0;
  pid_t r = wait_child_or_sig(pid, &st);
  if (r == (pid_t)-2 || g_shard_sig) {
    pid_t one[1] = { pid };
    kill_and_reap_pgs(one, 1);
    *sig_out = (int)g_shard_sig;
    return -1;
  }
  if (r != pid) {
    pid_t one[1] = { pid };
    kill_and_reap_pgs(one, 1);
    return -1;
  }
  return WIFEXITED(st) ? WEXITSTATUS(st) : 1;
}

static char **svec_to_argv(const svec *v) {
  char **av = (char **)malloc((v->len + 1) * sizeof(char *));
  if (!av) _exit(126);
  for (size_t i = 0; i < v->len; i++) av[i] = v->items[i];
  av[v->len] = NULL;
  return av;
}

typedef struct {
  char *name;
  char *src_path;
  char obj_key[33];
  char *obj_path;
  char *obj_tmp;
  int hit;
  int need_compile;
} shard_item;

static int cmd_build_shards(int argc, char **argv) {
  if (argc != 14) return 125;
  const char *manifest_path = argv[2];
  const char *target_path = argv[3];
  const char *mode = argv[4];
  const char *cache = argv[5];
  const char *ccv_arg = argv[6];
  const char *mf_flags = argv[7];
  const char *rt_dir = argv[8];
  const char *ldf_flags = argv[9];
  const char *to_path = argv[10];
  const char *bo_or_fo_path = argv[11];
  const char *log_path = argv[12];
  const char *jobs_arg = argv[13];

  int is_fuzz_lib = 0;
  if (strcmp(mode, "bin") == 0) {
    is_fuzz_lib = 0;
  } else if (strcmp(mode, "fuzz_lib") == 0) {
    is_fuzz_lib = 1;
  } else {
    log_msg_to(log_path, "build-shards: invalid mode");
    return 5;
  }

  g_shard_sig = 0;
  (void)setup_sig_pipe();
  struct sigaction sa;
  memset(&sa, 0, sizeof(sa));
  sa.sa_handler = shard_sig_handler;
  sigemptyset(&sa.sa_mask);
  sa.sa_flags = 0;
  sigaction(SIGINT, &sa, NULL);
  sigaction(SIGTERM, &sa, NULL);
  sigaction(SIGHUP, &sa, NULL);
  sa.sa_flags = SA_NOCLDSTOP;
  sigaction(SIGCHLD, &sa, NULL);

  int rc = 5;
  long mypid = (long)getpid();
  char *shard_dir = dirname_of(manifest_path);
  char *header_name = NULL;
  char *header_path = NULL;
  char *header_data = NULL;
  size_t header_len = 0;
  sbuf mflags_raw;
  sb_init(&mflags_raw);
  svec mflags_vec, cc_vec, mf_vec, ldf_vec, ar_vec, shard_names, tracked_tmps;
  sv_init(&mflags_vec);
  sv_init(&cc_vec);
  sv_init(&mf_vec);
  sv_init(&ldf_vec);
  sv_init(&ar_vec);
  sv_init(&shard_names);
  sv_init(&tracked_tmps);
  char *cc_path = NULL;
  char *cc_rp = NULL;
  sbuf ccv;
  sb_init(&ccv);
  shard_item *shards = NULL;
  size_t nshards = 0;
  char *pch_h_path = NULL;
  char *pch_path = NULL;
  char *pch_tmp = NULL;
  char *pch_log = NULL;
  char *target_tmp = NULL;
  char *link_log = NULL;
  sbuf log_base;
  sb_init(&log_base);
  if (log_path && *log_path && strcmp(log_path, "-") != 0) {
    sb_adds(&log_base, log_path);
  } else {
    sb_adds(&log_base, target_path);
    sb_adds(&log_base, ".log");
  }

  /* 1. Parse and strictly validate manifest.txt */
  if (parse_shard_manifest(manifest_path, log_path, NULL, NULL, &mflags_raw, &mflags_vec, &header_name, &shard_names) < 0) {
    goto cleanup;
  }

  /* 2. Resolve CC, CCV, cacheability */
  const char *cc = env_nonempty("CC");
  if (cc) {
    while (*cc == ' ' || *cc == '\t') cc++;
    if (!*cc) cc = NULL;
  }
  if (!cc) cc = "cc";
  split_words_into(cc, &cc_vec);
  if (cc_vec.len == 0) {
    log_msg_to(log_path, "build-shards: empty CC");
    goto cleanup;
  }
  split_words_into(mf_flags, &mf_vec);
  split_words_into(ldf_flags, &ldf_vec);
  if (is_fuzz_lib) {
    const char *ar = env_nonempty("AR");
    if (!ar) ar = "ar";
    split_words_into(ar, &ar_vec);
    if (ar_vec.len == 0) {
      log_msg_to(log_path, "build-shards: empty AR");
      goto cleanup;
    }
  }

  int no_cache = env_nonempty("TLAC_NO_CACHE") != NULL;
  int cc_has_ws = (strchr(cc, ' ') != NULL || strchr(cc, '\t') != NULL);
  cc_path = cc_has_ws ? NULL : find_in_path(cc);
  cc_rp = cc_path ? realpath(cc_path, NULL) : NULL;
  char cc_st[128] = "";
  int cc_cacheable = 0;
  if (!no_cache && cc_rp && stat_sig(cc_rp, cc_st, sizeof(cc_st)) == 0) {
    if (is_elf(cc_rp) || strncmp(cc_rp, "/nix/store/", 11) == 0) {
      cc_cacheable = 1;
    }
  }
  int cache_writable = (!no_cache && cache && *cache && is_dir(cache) && access(cache, W_OK) == 0);
  int cache_enabled = (cc_cacheable && cache_writable);

  if (ccv_arg && *ccv_arg) {
    sb_adds(&ccv, ccv_arg);
  } else {
    svec vcmd;
    sv_init(&vcmd);
    for (size_t i = 0; i < cc_vec.len; i++) sv_push(&vcmd, cc_vec.items[i]);
    sv_push(&vcmd, "--version");
    char **vav = svec_to_argv(&vcmd);
    run_cmd_first_line(vav, 0, &ccv);
    free(vav);
    sv_free(&vcmd);
  }
  int is_clang = (strstr(sb_str(&ccv), "clang") != NULL || strstr(sb_str(&ccv), "Clang") != NULL);

  /* 3. Read common header & compute pch_key */
  header_path = path_join(shard_dir, header_name);
  header_data = read_file_all(header_path, &header_len);
  if (!header_data) {
    log_msg_to(log_path, "build-shards: cannot read shard header");
    goto cleanup;
  }

  char pch_key_full[65];
  char pch_key[33];
  {
    sha256_ctx ctx;
    sha256_init(&ctx);
    sha256_update_str(&ctx, "pch-v1|");
    sha256_update_field(&ctx, "mode", mode);
    sha256_update_field(&ctx, "cc", cc);
    sha256_update_field(&ctx, "cc_rp", cc_rp ? cc_rp : "");
    sha256_update_field(&ctx, "cc_st", cc_st);
    sha256_update_field(&ctx, "ccv", sb_str(&ccv));
    sha256_update_field(&ctx, "mf", mf_flags);
    sha256_update_field(&ctx, "mflags", sb_str(&mflags_raw));
    /* Hash all regular .h files in rt_dir (covers tlac.h, fuzz_rt.h, etc.) */
    if (rt_dir && *rt_dir && is_dir(rt_dir)) {
      svec rths;
      sv_init(&rths);
      list_dir_reg_sorted(rt_dir, ".h", &rths);
      for (size_t i = 0; i < rths.len; i++) {
        sha256_update(&ctx, "\0RTH:", 5);
        sha256_update_str(&ctx, rths.items[i]);
        sha256_update(&ctx, "\0", 1);
        char *fp = path_join(rt_dir, rths.items[i]);
        int frc = sha256_update_file_framed(&ctx, fp);
        free(fp);
        if (frc < 0) {
          sv_free(&rths);
          log_msg_to(log_path, "build-shards: failed to read rt header");
          goto cleanup;
        }
      }
      sv_free(&rths);
    }
    static const char *const env_keys[] = {
      "CFLAGS", "CPATH", "C_INCLUDE_PATH", "COMPILER_PATH",
      "NIX_CC", "NIX_CFLAGS_COMPILE", "NIX_LDFLAGS",
      "NIX_HARDENING_ENABLE", "NIX_ENFORCE_NO_NATIVE",
      "TLAC_FUZZ_CFLAGS", "TLAC_LTO", "TLAC_COUNT", "TLAC_FUZZ_LIB",
      "TLAC_LIB_ONLY", "TLAC_NOFAST", "TLAC_STATS", "TLAC_DUMP_DOT",
      "TLAC_ASSERT_LAZY", "TLAC_ORACLE", "TLAC_ANY",
      "TLAC_WORK_CYCLE", "TLAC_WORK_MACRO", "TLAC_WORK_ACTION", "TLAC_WORK64"
    };
    for (size_t i = 0; i < sizeof(env_keys) / sizeof(env_keys[0]); i++) {
      sha256_update_field(&ctx, env_keys[i], getenv(env_keys[i]));
    }
    sha256_update(&ctx, "\0HDR:", 5);
    sha256_update_str(&ctx, header_name);
    sha256_update(&ctx, "\0", 1);
    sha256_update(&ctx, header_data, header_len);
    sha256_final_hex(&ctx, pch_key_full);
    memcpy(pch_key, pch_key_full, 32);
    pch_key[32] = 0;
  }

  /* 4. Check sites.h inclusion rule (ONLY when TLAC_COUNT or TLAC_FUZZ active) */
  int need_sites = compute_need_sites(is_fuzz_lib, mf_flags, sb_str(&mflags_raw));
  char sites_tag[80] = "disabled";
  if (need_sites) {
    char *sites_path = path_join(shard_dir, "sites.h");
    char sh[65];
    if (sha256_file_hex(sites_path, sh) == 0) {
      snprintf(sites_tag, sizeof(sites_tag), "present:%s", sh);
    } else {
      snprintf(sites_tag, sizeof(sites_tag), "absent");
    }
    free(sites_path);
  }

  /* 5. Compute obj_key per shard & check .o cache */
  nshards = shard_names.len;
  shards = (shard_item *)calloc(nshards, sizeof(shard_item));
  if (!shards) _exit(126);

  size_t n_hits = 0, n_misses = 0, n_compile = 0;
  for (size_t i = 0; i < nshards; i++) {
    shards[i].name = xstrdup(shard_names.items[i]);
    shards[i].src_path = path_join(shard_dir, shards[i].name);
    sha256_ctx octx;
    sha256_init(&octx);
    sha256_update_str(&octx, "obj-v1|");
    sha256_update(&octx, pch_key_full, 64);
    sha256_update_field(&octx, "sites", need_sites ? sites_tag : "off");
    if (sha256_update_file(&octx, shards[i].src_path) < 0) {
      log_msg_to(log_path, "build-shards: cannot read shard source file");
      goto cleanup;
    }
    char oh[65];
    sha256_final_hex(&octx, oh);
    memcpy(shards[i].obj_key, oh, 32);
    shards[i].obj_key[32] = 0;

    if (cache_enabled) {
      sbuf op;
      sb_init(&op);
      sb_adds(&op, cache); sb_adds(&op, "/obj-"); sb_adds(&op, shards[i].obj_key); sb_adds(&op, ".o");
      shards[i].obj_path = xstrdup(sb_str(&op));
      sb_free(&op);

      struct stat st;
      if (stat(shards[i].obj_path, &st) == 0 && S_ISREG(st.st_mode) && st.st_size > 0) {
        (void)utimensat(AT_FDCWD, shards[i].obj_path, NULL, 0);
        shards[i].hit = 1;
        n_hits++;
      } else {
        n_misses++;
        /* Deduplicate identical content misses within the same manifest */
        int is_dup = 0;
        for (size_t j = 0; j < i; j++) {
          if (shards[j].need_compile && strcmp(shards[j].obj_key, shards[i].obj_key) == 0) {
            is_dup = 1;
            break;
          }
        }
        if (!is_dup) {
          char suf[64];
          snprintf(suf, sizeof(suf), ".tmp.%ld.%zu", mypid, i);
          sbuf ot;
          sb_init(&ot);
          sb_adds(&ot, shards[i].obj_path);
          sb_adds(&ot, suf);
          shards[i].obj_tmp = xstrdup(sb_str(&ot));
          sv_push(&tracked_tmps, shards[i].obj_tmp);
          sb_free(&ot);
          shards[i].need_compile = 1;
          n_compile++;
        }
      }
    } else {
      char suf[64];
      snprintf(suf, sizeof(suf), ".obj.tmp.%ld.%zu.o", mypid, i);
      sbuf ot;
      sb_init(&ot);
      sb_adds(&ot, target_path);
      sb_adds(&ot, suf);
      shards[i].obj_path = xstrdup(sb_str(&ot));
      shards[i].obj_tmp = xstrdup(sb_str(&ot));
      sv_push(&tracked_tmps, shards[i].obj_tmp);
      sb_free(&ot);
      shards[i].need_compile = 1;
      n_misses++;
      n_compile++;
    }
  }

  /* 6. Step 1: PCH check / build (Clang + cache_enabled only) */
  int pch_hit = 0;
  int use_pch = 0;
  if (is_clang && cache_enabled) {
    sbuf ph, pp;
    sb_init(&ph); sb_init(&pp);
    sb_adds(&ph, cache); sb_adds(&ph, "/pch-"); sb_adds(&ph, pch_key); sb_adds(&ph, ".h");
    sb_adds(&pp, cache); sb_adds(&pp, "/pch-"); sb_adds(&pp, pch_key); sb_adds(&pp, ".pch");
    pch_h_path = xstrdup(sb_str(&ph));
    pch_path = xstrdup(sb_str(&pp));
    sb_free(&ph); sb_free(&pp);

    struct stat pst;
    if (stat(pch_path, &pst) == 0 && S_ISREG(pst.st_mode) && pst.st_size > 0) {
      /* Refresh ONLY .pch mtime (NEVER touch .h while .pch exists!) */
      (void)utimensat(AT_FDCWD, pch_path, NULL, 0);
      pch_hit = 1;
      use_pch = 1;
    } else if (n_compile > 0) {
      if (ensure_file_once(pch_h_path, header_data, header_len, mypid) == 0) {
        if (stat(pch_path, &pst) == 0 && S_ISREG(pst.st_mode) && pst.st_size > 0) {
          /* Concurrent builder already published .pch: take PCH hit without touching .h */
          (void)utimensat(AT_FDCWD, pch_path, NULL, 0);
          pch_hit = 1;
          use_pch = 1;
        } else {
          /* Refresh orphan .h mtime before compiling a brand-new .pch so concurrent
           * gc_cache cannot evict an old orphan .h mid-compile. */
          (void)utimensat(AT_FDCWD, pch_h_path, NULL, 0);
          char suf[64];
          snprintf(suf, sizeof(suf), ".tmp.%ld", mypid);
          sbuf pt, pl;
          sb_init(&pt); sb_init(&pl);
          sb_adds(&pt, pch_path); sb_adds(&pt, suf);
          sb_adds(&pl, sb_str(&log_base)); sb_adds(&pl, ".tmp.");
          char pids[32];
          snprintf(pids, sizeof(pids), "%ld.pch.log", mypid);
          sb_adds(&pl, pids);
          pch_tmp = xstrdup(sb_str(&pt));
          pch_log = xstrdup(sb_str(&pl));
          sv_push(&tracked_tmps, pch_tmp);
          sv_push(&tracked_tmps, pch_log);
          sb_free(&pt); sb_free(&pl);

          svec pav;
          sv_init(&pav);
          for (size_t i = 0; i < cc_vec.len; i++) sv_push(&pav, cc_vec.items[i]);
          for (size_t i = 0; i < mf_vec.len; i++) sv_push(&pav, mf_vec.items[i]);
          for (size_t i = 0; i < mflags_vec.len; i++) sv_push(&pav, mflags_vec.items[i]);
          /* Deliberately do NOT pass -I shard_dir here: common.h may only include
           * rt headers (hashed into pch_key) and system headers, never shard-local files. */
          if (rt_dir && *rt_dir) { sv_push(&pav, "-I"); sv_push(&pav, rt_dir); }
          sv_push(&pav, "-x"); sv_push(&pav, "c-header");
          sv_push(&pav, pch_h_path);
          sv_push(&pav, "-o"); sv_push(&pav, pch_tmp);
          char **avp = svec_to_argv(&pav);
          int sig_hit = 0;
          int prc = run_pg_cmd_wait(avp, pch_log, &sig_hit);
          free(avp);
          sv_free(&pav);
          if (sig_hit) {
            rc = 128 + sig_hit;
            goto cleanup;
          }
          struct stat ptst;
          if (prc == 0 && stat(pch_tmp, &ptst) == 0 && S_ISREG(ptst.st_mode) && ptst.st_size > 0) {
            if (rename(pch_tmp, pch_path) == 0 ||
                (stat(pch_path, &ptst) == 0 && S_ISREG(ptst.st_mode) && ptst.st_size > 0)) {
              use_pch = 1;
            }
          }
          unlink(pch_tmp);
          unlink(pch_log);
        }
      }
    }
  }

  /* 7. Step 3: Parallel C11 worker pool for cache-miss shards */
  if (n_compile > 0) {
    long req_jobs = strtol(jobs_arg, NULL, 10);
    if (req_jobs <= 0) {
      long nc = sysconf(_SC_NPROCESSORS_ONLN);
      if (nc <= 0) nc = 4;
      req_jobs = (nc > 12) ? 12 : nc;
    }
    size_t workers = (size_t)req_jobs;
    if (workers > n_compile) workers = n_compile;
    if (workers < 1) workers = 1;

    size_t *compile_idx = (size_t *)malloc(n_compile * sizeof(size_t));
    pid_t *slot_pid = (pid_t *)calloc(workers, sizeof(pid_t));
    size_t *slot_si = (size_t *)calloc(workers, sizeof(size_t));
    char **slot_log = (char **)calloc(workers, sizeof(char *));
    if (!compile_idx || !slot_pid || !slot_si || !slot_log) _exit(126);

    size_t ci = 0;
    for (size_t i = 0; i < nshards; i++) {
      if (shards[i].need_compile) compile_idx[ci++] = i;
    }

    size_t next_job = 0;
    size_t active = 0;
    int failed = 0;

    while (!g_shard_sig && (!failed && (next_job < n_compile || active > 0))) {
      while (!g_shard_sig && !failed && active < workers && next_job < n_compile) {
        size_t si = compile_idx[next_job++];
        size_t slot = 0;
        while (slot < workers && slot_pid[slot] > 0) slot++;

        char lsuf[64];
        snprintf(lsuf, sizeof(lsuf), ".tmp.%ld.%zu.log", mypid, si);
        sbuf cl;
        sb_init(&cl);
        sb_adds(&cl, sb_str(&log_base));
        sb_adds(&cl, lsuf);
        slot_log[slot] = xstrdup(sb_str(&cl));
        sv_push(&tracked_tmps, slot_log[slot]);
        sb_free(&cl);

        svec cav;
        sv_init(&cav);
        for (size_t i = 0; i < cc_vec.len; i++) sv_push(&cav, cc_vec.items[i]);
        for (size_t i = 0; i < mf_vec.len; i++) sv_push(&cav, mf_vec.items[i]);
        for (size_t i = 0; i < mflags_vec.len; i++) sv_push(&cav, mflags_vec.items[i]);
        if (rt_dir && *rt_dir) { sv_push(&cav, "-I"); sv_push(&cav, rt_dir); }
        sv_push(&cav, "-I"); sv_push(&cav, shard_dir);
        if (use_pch) {
          sv_push(&cav, "-include-pch");
          sv_push(&cav, pch_path);
          sv_push(&cav, "-Xclang");
          sv_push(&cav, "-fno-validate-pch");
        } else {
          sv_push(&cav, "-include");
          sv_push(&cav, header_path);
        }
        sv_push(&cav, "-c");
        sv_push(&cav, shards[si].src_path);
        sv_push(&cav, "-o");
        sv_push(&cav, shards[si].obj_tmp);

        char **avp = svec_to_argv(&cav);
        pid_t cpid = spawn_pg_cmd(avp, slot_log[slot]);
        free(avp);
        sv_free(&cav);

        if (cpid < 0) {
          failed = 1;
          log_msg_to(log_path, "build-shards: fork failed");
          free(slot_log[slot]);
          slot_log[slot] = NULL;
          break;
        }
        slot_pid[slot] = cpid;
        slot_si[slot] = si;
        active++;
      }

      if (failed || g_shard_sig || active == 0) break;

      int st = 0;
      pid_t done = wait_child_or_sig(-1, &st);
      if (done == (pid_t)-2 || g_shard_sig) break;
      if (done < 0) {
        failed = 1;
        break;
      }
      size_t slot = workers;
      for (size_t s = 0; s < workers; s++) {
        if (slot_pid[s] == done) { slot = s; break; }
      }
      if (slot == workers) continue;
      size_t si = slot_si[slot];
      slot_pid[slot] = 0;
      active--;

      if (WIFEXITED(st) && WEXITSTATUS(st) == 0) {
        struct stat tst;
        if (stat(shards[si].obj_tmp, &tst) != 0 || !S_ISREG(tst.st_mode) || tst.st_size <= 0) {
          failed = 1;
          log_msg_to(log_path, "build-shards: compiler produced empty or missing object file");
          unlink(shards[si].obj_tmp);
        } else if (cache_enabled) {
          if (rename(shards[si].obj_tmp, shards[si].obj_path) < 0) {
            struct stat ost;
            if (!(stat(shards[si].obj_path, &ost) == 0 && S_ISREG(ost.st_mode) && ost.st_size > 0)) {
              failed = 1;
              log_msg_to(log_path, "build-shards: failed to commit cached object file");
            }
            unlink(shards[si].obj_tmp);
          }
        }
        unlink(slot_log[slot]);
      } else {
        failed = 1;
        unlink(shards[si].obj_tmp);
        append_file_to_log(slot_log[slot], log_path);
        unlink(slot_log[slot]);
      }
      free(slot_log[slot]);
      slot_log[slot] = NULL;
    }

    if (active > 0) {
      kill_and_reap_pgs(slot_pid, workers);
    }
    for (size_t s = 0; s < workers; s++) {
      if (slot_log[s]) {
        unlink(slot_log[s]);
        free(slot_log[s]);
      }
    }
    free(compile_idx);
    free(slot_pid);
    free(slot_si);
    free(slot_log);

    if (g_shard_sig) {
      rc = 128 + (int)g_shard_sig;
      goto cleanup;
    }
    if (failed) {
      rc = 5;
      goto cleanup;
    }
  }

  /* 8. Step 4: Link (bin) or Archive (fuzz_lib) */
  if (g_shard_sig) {
    rc = 128 + (int)g_shard_sig;
    goto cleanup;
  }
  {
    char tsuf[64], lsuf[64];
    snprintf(tsuf, sizeof(tsuf), ".tmp.%ld", mypid);
    snprintf(lsuf, sizeof(lsuf), ".tmp.%ld.link.log", mypid);
    sbuf tt, ll;
    sb_init(&tt); sb_init(&ll);
    sb_adds(&tt, target_path); sb_adds(&tt, tsuf);
    sb_adds(&ll, sb_str(&log_base)); sb_adds(&ll, lsuf);
    target_tmp = xstrdup(sb_str(&tt));
    link_log = xstrdup(sb_str(&ll));
    sv_push(&tracked_tmps, target_tmp);
    sv_push(&tracked_tmps, link_log);
    sb_free(&tt); sb_free(&ll);

    svec lav;
    sv_init(&lav);
    if (is_fuzz_lib) {
      unlink(target_tmp);
      for (size_t i = 0; i < ar_vec.len; i++) sv_push(&lav, ar_vec.items[i]);
      sv_push(&lav, "rcs");
      sv_push(&lav, target_tmp);
      for (size_t i = 0; i < nshards; i++) sv_push(&lav, shards[i].obj_path);
      if (to_path && *to_path && strcmp(to_path, "-") != 0) sv_push(&lav, to_path);
      if (bo_or_fo_path && *bo_or_fo_path && strcmp(bo_or_fo_path, "-") != 0) sv_push(&lav, bo_or_fo_path);
    } else {
      for (size_t i = 0; i < cc_vec.len; i++) sv_push(&lav, cc_vec.items[i]);
      for (size_t i = 0; i < mf_vec.len; i++) sv_push(&lav, mf_vec.items[i]);
      for (size_t i = 0; i < ldf_vec.len; i++) sv_push(&lav, ldf_vec.items[i]);
      for (size_t i = 0; i < nshards; i++) sv_push(&lav, shards[i].obj_path);
      if (to_path && *to_path && strcmp(to_path, "-") != 0) sv_push(&lav, to_path);
      if (bo_or_fo_path && *bo_or_fo_path && strcmp(bo_or_fo_path, "-") != 0) sv_push(&lav, bo_or_fo_path);
      sv_push(&lav, "-o");
      sv_push(&lav, target_tmp);
    }

    char **avp = svec_to_argv(&lav);
    int sig_hit = 0;
    int lrc = run_pg_cmd_wait(avp, link_log, &sig_hit);
    free(avp);
    sv_free(&lav);

    if (sig_hit) {
      rc = 128 + sig_hit;
      goto cleanup;
    }
    if (lrc != 0) {
      append_file_to_log(link_log, log_path);
      rc = 5;
      goto cleanup;
    }
    unlink(link_log);
    if (rename(target_tmp, target_path) < 0) {
      log_msg_to(log_path, "build-shards: failed to move built target into place");
      rc = 5;
      goto cleanup;
    }
  }

  if (env_nonempty("TLAC_SHARD_STATS")) {
    fprintf(stderr, "shards=%zu hits=%zu misses=%zu pch_hit=%d\n",
            nshards, n_hits, n_misses, pch_hit);
    fflush(stderr);
  }
  rc = 0;

cleanup:
  teardown_sig_pipe();
  unlink_tracked_tmps(&tracked_tmps);
  if (shards) {
    for (size_t i = 0; i < nshards; i++) {
      free(shards[i].name);
      free(shards[i].src_path);
      free(shards[i].obj_path);
      free(shards[i].obj_tmp);
    }
    free(shards);
  }
  free(pch_h_path);
  free(pch_path);
  free(pch_tmp);
  free(pch_log);
  free(target_tmp);
  free(link_log);
  free(cc_rp);
  free(cc_path);
  free(header_data);
  free(header_path);
  free(header_name);
  free(shard_dir);
  sb_free(&log_base);
  sb_free(&ccv);
  sb_free(&mflags_raw);
  sv_free(&mflags_vec);
  sv_free(&cc_vec);
  sv_free(&mf_vec);
  sv_free(&ldf_vec);
  sv_free(&ar_vec);
  sv_free(&shard_names);
  sv_free(&tracked_tmps);
  return rc;
}

int main(int argc, char **argv) {
  signal(SIGPIPE, SIG_IGN);
  if (argc >= 2 && strcmp(argv[1], "--prep") == 0) return cmd_prep(argc, argv);
  if (argc >= 2 && strcmp(argv[1], "--probe-lld") == 0) return cmd_probe_lld(argc, argv);
  if (argc >= 2 && strcmp(argv[1], "--snap") == 0) return cmd_snap(argc, argv);
  if (argc >= 2 && strcmp(argv[1], "--hash-shards") == 0) return cmd_hash_shards(argc, argv);
  if (argc >= 2 && strcmp(argv[1], "--build-shards") == 0) return cmd_build_shards(argc, argv);

  int replay = (argc == 11 && strcmp(argv[1], "--replay") == 0);
  if (!replay && argc != 13) return 125;
  int off = replay ? 1 : 0;
  const char *sock = argv[1 + off], *lock = argv[2 + off], *stddir = argv[3 + off], *idle = argv[4 + off], *cp = argv[5 + off];
  if (replay) {
    const char *ei = getenv("TLAC_DAEMON_IDLE"), *nd = getenv("TLAC_NO_DAEMON");
    if (ei && *ei) idle = ei;
    if ((nd && *nd) || strlen(sock) > 100) return exec_replay_java(cp, argv[7], argv[8], argv[9], stddir, argv[10]);
  }
  int fd = connect_or_spawn(sock, lock, stddir, idle, cp);
  if (fd < 0) return replay ? exec_replay_java(cp, argv[7], argv[8], argv[9], stddir, argv[10]) : 125;
  char *body = replay ? read_stdin_all() : NULL;
  if (replay && !body) { close(fd); return 125; }
  const char *flds[7];
  int nf = replay ? 6 : 7;
  if (replay) { flds[0] = "REPLAY"; flds[1] = argv[7]; flds[2] = argv[8]; flds[3] = argv[9]; flds[4] = argv[10]; flds[5] = body; }
  else for (int i = 0; i < 7; i++) flds[i] = argv[6 + i];
  size_t total = 0;
  for (int i = 0; i < nf; i++) total += strlen(flds[i]) + 1;
  uint8_t *req = (uint8_t *)malloc(4 + total);
  if (!req) { free(body); close(fd); return 125; }
  uint32_t net_len = htonl((uint32_t)total);
  memcpy(req, &net_len, 4);
  uint8_t *q = req + 4;
  for (int i = 0; i < nf; i++) { size_t l = strlen(flds[i]) + 1; memcpy(q, flds[i], l); q += l; }
  free(body);
  int ok = write_all(fd, req, 4 + total);
  free(req);
  uint32_t hdr[2], elen_n;
  if (ok < 0 || read_all(fd, hdr, 8) < 0 || copy_stream(fd, 1, ntohl(hdr[1])) < 0
      || read_all(fd, &elen_n, 4) < 0 || copy_stream(fd, 2, ntohl(elen_n)) < 0) { close(fd); return 125; }
  close(fd);
  return (int32_t)ntohl(hdr[0]);
}
