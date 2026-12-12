#include "fuzz_rt.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t rng_state = 0x9e3779b97f4a7c15ull;

static uint64_t next_u64(void) {
  uint64_t x = rng_state;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  rng_state = x;
  return x;
}

static uint64_t fnv1a(const char *s, size_t n) {
  uint64_t h = 14695981039346656037ull;
  for (size_t i = 0; i < n; i++) {
    h ^= (unsigned char)s[i];
    h *= 1099511628211ull;
  }
  return h;
}

typedef struct {
  char **strs;
  size_t *lens;
  uint64_t *hashes;
  size_t count;
  size_t cap;
  uint32_t *ht;
  size_t ht_cap;
} str_tab;

static void stab_init(str_tab *t) {
  memset(t, 0, sizeof(*t));
  t->cap = 256;
  t->ht_cap = 1024;
  t->strs = malloc(t->cap * sizeof(char *));
  t->lens = malloc(t->cap * sizeof(size_t));
  t->hashes = malloc(t->cap * sizeof(uint64_t));
  t->ht = calloc(t->ht_cap, sizeof(uint32_t));
  if (!t->strs || !t->lens || !t->hashes || !t->ht) abort();
}

static void stab_free(str_tab *t) {
  for (size_t i = 0; i < t->count; i++) free(t->strs[i]);
  free(t->strs);
  free(t->lens);
  free(t->hashes);
  free(t->ht);
}

static void stab_grow_ht(str_tab *t) {
  size_t nc = t->ht_cap * 2;
  uint32_t *nh = calloc(nc, sizeof(uint32_t));
  if (!nh) abort();
  size_t mask = nc - 1;
  for (size_t i = 0; i < t->count; i++) {
    size_t pos = (size_t)t->hashes[i] & mask;
    while (nh[pos]) pos = (pos + 1) & mask;
    nh[pos] = (uint32_t)(i + 1);
  }
  free(t->ht);
  t->ht = nh;
  t->ht_cap = nc;
}

static uint32_t stab_intern(str_tab *t, const char *s, size_t len, int *is_new) {
  uint64_t h = fnv1a(s, len);
  size_t mask = t->ht_cap - 1;
  size_t pos = (size_t)h & mask;
  while (t->ht[pos]) {
    uint32_t id = t->ht[pos] - 1;
    if (t->hashes[id] == h && t->lens[id] == len && memcmp(t->strs[id], s, len) == 0) {
      if (is_new) *is_new = 0;
      return id;
    }
    pos = (pos + 1) & mask;
  }
  if ((t->count + 1) * 10 >= t->ht_cap * 7) {
    stab_grow_ht(t);
    mask = t->ht_cap - 1;
    pos = (size_t)h & mask;
    while (t->ht[pos]) pos = (pos + 1) & mask;
  }
  if (t->count == t->cap) {
    t->cap *= 2;
    t->strs = realloc(t->strs, t->cap * sizeof(char *));
    t->lens = realloc(t->lens, t->cap * sizeof(size_t));
    t->hashes = realloc(t->hashes, t->cap * sizeof(uint64_t));
    if (!t->strs || !t->lens || !t->hashes) abort();
  }
  uint32_t id = (uint32_t)t->count++;
  char *cp = malloc(len + 1);
  if (!cp) abort();
  memcpy(cp, s, len);
  cp[len] = 0;
  t->strs[id] = cp;
  t->lens[id] = len;
  t->hashes[id] = h;
  t->ht[pos] = id + 1;
  if (is_new) *is_new = 1;
  return id;
}

typedef struct {
  uint32_t u;
  uint32_t v;
  uint32_t act;
} edge_key;

typedef struct {
  edge_key *keys;
  uint64_t *hashes;
  size_t count;
  size_t cap;
  uint32_t *ht;
  size_t ht_cap;
} edge_tab;

static uint64_t edge_hash(edge_key k) {
  uint64_t h = ((uint64_t)k.u << 32) ^ k.v;
  h ^= (uint64_t)k.act * 0x9e3779b97f4a7c15ull;
  h ^= h >> 30;
  h *= 0xbf58476d1ce4e5b9ull;
  h ^= h >> 27;
  h *= 0x94d049bb133111ebull;
  return h ^ (h >> 31);
}

static void etab_init(edge_tab *t) {
  memset(t, 0, sizeof(*t));
  t->cap = 512;
  t->ht_cap = 2048;
  t->keys = malloc(t->cap * sizeof(edge_key));
  t->hashes = malloc(t->cap * sizeof(uint64_t));
  t->ht = calloc(t->ht_cap, sizeof(uint32_t));
  if (!t->keys || !t->hashes || !t->ht) abort();
}

static void etab_free(edge_tab *t) {
  free(t->keys);
  free(t->hashes);
  free(t->ht);
}

static void etab_grow_ht(edge_tab *t) {
  size_t nc = t->ht_cap * 2;
  uint32_t *nh = calloc(nc, sizeof(uint32_t));
  if (!nh) abort();
  size_t mask = nc - 1;
  for (size_t i = 0; i < t->count; i++) {
    size_t pos = (size_t)t->hashes[i] & mask;
    while (nh[pos]) pos = (pos + 1) & mask;
    nh[pos] = (uint32_t)(i + 1);
  }
  free(t->ht);
  t->ht = nh;
  t->ht_cap = nc;
}

static int etab_insert(edge_tab *t, edge_key k) {
  uint64_t h = edge_hash(k);
  size_t mask = t->ht_cap - 1;
  size_t pos = (size_t)h & mask;
  while (t->ht[pos]) {
    uint32_t id = t->ht[pos] - 1;
    if (t->hashes[id] == h && t->keys[id].u == k.u && t->keys[id].v == k.v && t->keys[id].act == k.act) {
      return 0;
    }
    pos = (pos + 1) & mask;
  }
  if ((t->count + 1) * 10 >= t->ht_cap * 7) {
    etab_grow_ht(t);
    mask = t->ht_cap - 1;
    pos = (size_t)h & mask;
    while (t->ht[pos]) pos = (pos + 1) & mask;
  }
  if (t->count == t->cap) {
    t->cap *= 2;
    t->keys = realloc(t->keys, t->cap * sizeof(edge_key));
    t->hashes = realloc(t->hashes, t->cap * sizeof(uint64_t));
    if (!t->keys || !t->hashes) abort();
  }
  uint32_t id = (uint32_t)t->count++;
  t->keys[id] = k;
  t->hashes[id] = h;
  t->ht[pos] = id + 1;
  return 1;
}

typedef struct {
  char *buf;
  size_t len;
  size_t cap;
} sbuf;

static void sb_init(sbuf *b) {
  b->cap = 256;
  b->len = 0;
  b->buf = malloc(b->cap);
  if (!b->buf) abort();
  b->buf[0] = 0;
}

static void sb_need(sbuf *b, size_t add) {
  if (b->len + add + 1 <= b->cap) return;
  size_t nc = b->cap;
  while (nc < b->len + add + 1) nc *= 2;
  b->buf = realloc(b->buf, nc);
  if (!b->buf) abort();
  b->cap = nc;
}

static void sb_put(sbuf *b, const char *s, size_t n) {
  sb_need(b, n);
  memcpy(b->buf + b->len, s, n);
  b->len += n;
  b->buf[b->len] = 0;
}

static void sb_put_esc(sbuf *b, const char *s, size_t n) {
  for (size_t i = 0; i < n; i++) {
    char c = s[i];
    if (c == '\\') sb_put(b, "\\\\", 2);
    else if (c == '\n') sb_put(b, "\\n", 2);
    else if (c == '\r') sb_put(b, "\\r", 2);
    else if (c == '\t') sb_put(b, "\\t", 2);
    else sb_put(b, &c, 1);
  }
}

static void format_cur_state(sbuf *out, char **vtmp, size_t *vcap) {
  out->len = 0;
  out->buf[0] = 0;
  int nv = tlac_fuzz_nvars();
  for (int i = 0; i < nv; i++) {
    if (i > 0) sb_put(out, "\t", 1);
    const char *vn = tlac_fuzz_var_name(i);
    assert(vn != NULL);
    sb_put(out, vn, strlen(vn));
    sb_put(out, "=", 1);
    tlac_v v = tlac_fuzz_cur_var(i);
    size_t need = tlac_v_format(v, *vtmp, *vcap);
    if (need + 1 > *vcap) {
      size_t nc = need + 64;
      *vtmp = realloc(*vtmp, nc);
      if (!*vtmp) abort();
      *vcap = nc;
      tlac_v_format(v, *vtmp, *vcap);
    }
    sb_put_esc(out, *vtmp, need);
  }
}

typedef struct {
  str_tab states;
  str_tab acts;
  edge_tab edges;
  uint8_t *is_init;
  size_t init_cap;
  sbuf sb;
  char *vtmp;
  size_t vcap;
  uint32_t cur_id;
  size_t resets;
  size_t steps;
  int emit_graph;
  sbuf log;
} drv_ctx;

static uint32_t intern_state(drv_ctx *c, const char *st, size_t len, int *is_new_out) {
  int is_new = 0;
  uint32_t id = stab_intern(&c->states, st, len, &is_new);
  if (is_new && c->emit_graph) {
    printf("S %u\t%.*s\n", id, (int)len, st);
  }
  if (is_new_out) *is_new_out = is_new;
  return id;
}

static uint32_t record_state(drv_ctx *c, int *is_new_out) {
  format_cur_state(&c->sb, &c->vtmp, &c->vcap);
  return intern_state(c, c->sb.buf, c->sb.len, is_new_out);
}

static void mark_init(drv_ctx *c, uint32_t id) {
  if (id >= c->init_cap) {
    size_t nc = c->init_cap ? c->init_cap * 2 : 256;
    while (nc <= id) nc *= 2;
    c->is_init = realloc(c->is_init, nc);
    if (!c->is_init) abort();
    memset(c->is_init + c->init_cap, 0, nc - c->init_cap);
    c->init_cap = nc;
  }
  if (!c->is_init[id]) {
    c->is_init[id] = 1;
    if (c->emit_graph) printf("I %u\n", id);
  }
}

static int record_edge(drv_ctx *c, uint32_t u, const char *act, uint32_t v) {
  const char *an = act ? act : "";
  uint32_t aid = stab_intern(&c->acts, an, strlen(an), NULL);
  int is_new = etab_insert(&c->edges, (edge_key){u, v, aid});
  if (is_new && c->emit_graph) {
    printf("E %u\t%s\t%u\n", u, an, v);
  }
  return is_new;
}

static int on_bfs_reset(void *p, size_t init_idx) {
  drv_ctx *c = (drv_ctx *)p;
  (void)init_idx;
  format_cur_state(&c->sb, &c->vtmp, &c->vcap);
  sb_put(&c->log, "R\t", 2);
  sb_put(&c->log, c->sb.buf, c->sb.len);
  sb_put(&c->log, "\n", 1);
  return TLAC_BFS_CB_OK;
}

static int on_bfs_step(void *p, const char *act, size_t step_idx, size_t succ_idx) {
  drv_ctx *c = (drv_ctx *)p;
  (void)succ_idx;
  assert(step_idx >= 1);
  assert(act != NULL);
  assert(strcmp(act, tlac_fuzz_last_act_name()) == 0);
  format_cur_state(&c->sb, &c->vtmp, &c->vcap);
  sb_put(&c->log, "T\t", 2);
  sb_put(&c->log, act, strlen(act));
  sb_put(&c->log, "\t", 1);
  sb_put(&c->log, c->sb.buf, c->sb.len);
  sb_put(&c->log, "\n", 1);
  return TLAC_BFS_CB_OK;
}

static size_t drv_save(void *p, void **buf) {
  drv_ctx *c = (drv_ctx *)p;
  *buf = c->log.buf;
  size_t n = c->log.len;
  sb_init(&c->log);
  return n;
}

static int drv_merge(void *p, const void *buf, size_t len) {
  drv_ctx *c = (drv_ctx *)p;
  if (len && ((const char *)buf)[len - 1] != '\n') return 1;
  sb_put(&c->log, (const char *)buf, len);
  return 0;
}

static void apply_log(drv_ctx *c) {
  const char *s = c->log.buf, *e = s + c->log.len;
  while (s < e) {
    const char *nl = memchr(s, '\n', (size_t)(e - s));
    assert(nl && s[1] == '\t');
    if (s[0] == 'R') {
      uint32_t id = intern_state(c, s + 2, (size_t)(nl - s - 2), NULL);
      mark_init(c, id);
      c->cur_id = id;
      c->resets++;
    } else {
      assert(s[0] == 'T');
      const char *a = s + 2;
      const char *t = memchr(a, '\t', (size_t)(nl - a));
      assert(t);
      char an[128];
      snprintf(an, sizeof(an), "%.*s", (int)(t - a), a);
      uint32_t nid = intern_state(c, t + 1, (size_t)(nl - t - 1), NULL);
      record_edge(c, c->cur_id, an, nid);
      c->cur_id = nid;
      c->steps++;
    }
    s = nl + 1;
  }
  c->log.len = 0;
}

int main(int argc, char **argv) {
  size_t max_states = argc > 1 ? (size_t)strtoull(argv[1], NULL, 10) : 10000;
  size_t max_edges = argc > 2 ? (size_t)strtoull(argv[2], NULL, 10) : 50000;
  int n_walks = argc > 3 ? atoi(argv[3]) : 12;
  int walk_steps = argc > 4 ? atoi(argv[4]) : 200;
  uint64_t seed = argc > 5 ? (uint64_t)strtoull(argv[5], NULL, 10) : 1;
  rng_state = seed ? seed * 0x9e3779b97f4a7c15ull : 0x123456789abcdef0ull;

  int irc = tlac_fuzz_init_model();
  const tlac_fuzz_err *ie = tlac_fuzz_last_error();
  printf("INIT_STATUS %d %s\n", irc, (ie && ie->prop_name) ? ie->prop_name : "-");
  if (irc != TLAC_OK) { fflush(stdout); return 0; }

  int nv = tlac_fuzz_nvars();
  printf("VARS %d", nv);
  for (int i = 0; i < nv; i++) printf(" %s", tlac_fuzz_var_name(i));
  printf("\n");

  int na = tlac_fuzz_nactions();
  printf("ACTS %d", na);
  for (int i = 0; i < na; i++) {
    const char *an = tlac_fuzz_action_name(i);
    printf(" %s", an ? an : "?");
  }
  printf("\n");
  printf("INIT_COUNT %zu\n", tlac_fuzz_init_count());

  drv_ctx ctx;
  memset(&ctx, 0, sizeof(ctx));
  stab_init(&ctx.states);
  stab_init(&ctx.acts);
  etab_init(&ctx.edges);
  sb_init(&ctx.sb);
  ctx.vcap = 256;
  ctx.vtmp = malloc(ctx.vcap);
  if (!ctx.vtmp) abort();
  ctx.emit_graph = 1;
  sb_init(&ctx.log);

  tlac_fuzz_stats_enable(1);
  tlac_bfs_opts opts = {max_states, 0, max_edges, TLAC_BFS_ALL_EDGES, drv_save, drv_merge};
  tlac_bfs_stats bst;
  int brc = tlac_bfs_replay(&opts, on_bfs_reset, on_bfs_step, &ctx, &bst);
  apply_log(&ctx);
  const tlac_fuzz_err *be = tlac_fuzz_last_error();
  printf("BFS_STATUS %d %s %zu %zu %zu %zu %d\n",
         brc, (be && be->prop_name) ? be->prop_name : "-",
         bst.states, bst.edges, bst.behaviours, bst.steps, bst.truncated);

  if (brc == TLAC_OK) {
    assert(bst.behaviours == ctx.resets);
    assert(bst.steps == ctx.steps);
    for (int a = 0; a < na; a++) {
      tlac_act_stat as;
      assert(tlac_fuzz_stats_get(a, &as));
      const char *an = tlac_fuzz_action_name(a);
      printf("ACT_STAT %s %llu %llu %llu %llu %llu\n",
             an ? an : "?",
             (unsigned long long)as.hits, (unsigned long long)as.edges,
             (unsigned long long)as.pairs, (unsigned long long)as.nondet_pairs,
             (unsigned long long)as.max_branch);
    }
    uint64_t h1 = tlac_fuzz_heap_bytes();
    tlac_bfs_opts min_opts = {max_states, 0, max_edges, TLAC_BFS_MIN_EDGE_COVER, NULL, NULL};
    tlac_bfs_stats bst2;
    int brc2 = tlac_bfs_replay(&min_opts, NULL, NULL, NULL, &bst2);
    assert(brc2 == TLAC_OK);
    assert(bst2.states == bst.states);
    assert(bst2.edges == bst.edges);
    assert(bst2.truncated == bst.truncated);
    uint64_t h2 = tlac_fuzz_heap_bytes();
    printf("HEAP_CHECK %llu %llu\n", (unsigned long long)h1, (unsigned long long)h2);
  }
  tlac_fuzz_stats_enable(0);

  size_t total_walk_steps = 0;
  size_t walk_new_states = 0;
  size_t walk_new_edges = 0;
  int walk_err_rc = TLAC_OK;
  const char *walk_err_prop = "-";
  tlac_v *sv_buf = nv > 0 ? malloc((size_t)nv * sizeof(tlac_v)) : NULL;
  tlac_v *cv_buf = nv > 0 ? malloc((size_t)nv * sizeof(tlac_v)) : NULL;
  if (nv > 0 && (!sv_buf || !cv_buf)) abort();

  for (int w = 0; w < n_walks; w++) {
    int rrc = tlac_fuzz_reset(next_u64());
    assert(rrc == TLAC_OK);
    int sn = 0;
    uint32_t cur = record_state(&ctx, &sn);
    if (sn) walk_new_states++;
    int use_step_api = (w >= n_walks / 2);
    for (int st = 0; st < walk_steps; st++) {
      if (!use_step_api) {
        int erc = tlac_fuzz_enumerate_next();
        if (erc != TLAC_OK) {
          if (walk_err_rc == TLAC_OK) {
            walk_err_rc = erc;
            const tlac_fuzz_err *we = tlac_fuzz_last_error();
            walk_err_prop = (we && we->prop_name) ? we->prop_name : "-";
          }
          break;
        }
        size_t nc = tlac_fuzz_next_count();
        if (nc == 0) break;
        size_t pick = (size_t)(next_u64() % nc);
        const char *an = tlac_fuzz_succ_act_name(pick);
        char an_copy[128];
        snprintf(an_copy, sizeof(an_copy), "%s", an ? an : "");
        if (nv > 0) assert(tlac_fuzz_succ_vars(pick, sv_buf, nv) == nv);
        int src = tlac_fuzz_select_next(pick);
        assert(src == TLAC_OK);
        assert(strcmp(an_copy, tlac_fuzz_last_act_name()) == 0);
        if (nv > 0) {
          assert(tlac_fuzz_cur_vars(cv_buf, nv) == nv);
          for (int i = 0; i < nv; i++) assert(tlac_v_eq(tlac_fuzz_cur_var(i), cv_buf[i]));
        }
        int ns = 0;
        uint32_t nxt = record_state(&ctx, &ns);
        if (ns) walk_new_states++;
        if (record_edge(&ctx, cur, an_copy, nxt)) walk_new_edges++;
        cur = nxt;
        total_walk_steps++;
      } else {
        int src = tlac_fuzz_step(next_u64());
        if (src != TLAC_OK) {
          const tlac_fuzz_err *we = tlac_fuzz_last_error();
          if (src == TLAC_ERR_DEADLOCK && we && we->status == TLAC_OK) break;
          if (walk_err_rc == TLAC_OK) {
            walk_err_rc = src;
            walk_err_prop = (we && we->prop_name) ? we->prop_name : "-";
          }
          break;
        }
        const char *an = tlac_fuzz_last_act_name();
        int ns = 0;
        uint32_t nxt = record_state(&ctx, &ns);
        if (ns) walk_new_states++;
        if (record_edge(&ctx, cur, an, nxt)) walk_new_edges++;
        cur = nxt;
        total_walk_steps++;
      }
    }
  }
  printf("WALK_SUMMARY %zu %d %s %zu %zu\n",
         total_walk_steps, walk_err_rc, walk_err_prop, walk_new_states, walk_new_edges);

  free(sv_buf);
  free(cv_buf);
  free(ctx.vtmp);
  free(ctx.sb.buf);
  free(ctx.log.buf);
  free(ctx.is_init);
  etab_free(&ctx.edges);
  stab_free(&ctx.acts);
  stab_free(&ctx.states);
  fflush(stdout);
  return 0;
}
