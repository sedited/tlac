#include "fuzz_rt.h"
#include <assert.h>
#include <sys/wait.h>
#include <signal.h>
#include <fcntl.h>
#include <errno.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static uint64_t rng_state = 0x123456789abcdef0ull;

static uint64_t next_u64(void) {
  uint64_t x = rng_state;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  rng_state = x;
  return x;
}

typedef struct {
  int ix_cnt;
  size_t resets;
  size_t steps;
  int saw_push;
  int saw_pop;
  int saw_flip;
} rich_bfs_ctx;

static int rich_bfs_reset(void *p, size_t init_idx) {
  rich_bfs_ctx *c = (rich_bfs_ctx *)p;
  (void)init_idx;
  int64_t v = tlac_v_int(tlac_fuzz_cur_var(c->ix_cnt));
  assert(v == 0 || v == 1);
  c->resets++;
  return TLAC_BFS_CB_OK;
}

static int rich_bfs_step(void *p, const char *act, size_t step_idx, size_t succ_idx) {
  rich_bfs_ctx *c = (rich_bfs_ctx *)p;
  (void)succ_idx;
  assert(step_idx >= 1);
  assert(act && act[0] != 0);
  assert(strcmp(act, tlac_fuzz_last_act_name()) == 0);
  assert(tlac_fuzz_last_act_seq() > 0);
  if (strcmp(act, "Push") == 0) c->saw_push = 1;
  if (strcmp(act, "Pop") == 0) c->saw_pop = 1;
  if (strcmp(act, "Flip") == 0) c->saw_flip = 1;
  int64_t v = tlac_v_int(tlac_fuzz_cur_var(c->ix_cnt));
  assert(v >= 0 && v <= 6);
  c->steps++;
  return TLAC_BFS_CB_OK;
}

static void run_rich_parallel(int ix_cnt);

static int run_rich(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_init_count() == 2);
  int ix_cnt = tlac_fuzz_var_index("cnt");
  int ix_items = tlac_fuzz_var_index("items");
  int ix_log = tlac_fuzz_var_index("log");
  int ix_rec = tlac_fuzz_var_index("rec");
  int ix_fn = tlac_fuzz_var_index("fn");
  assert(ix_cnt >= 0 && ix_items >= 0 && ix_log >= 0 && ix_rec >= 0 && ix_fn >= 0);

  int saw_init0 = 0, saw_init1 = 0;
  for (uint64_t p = 0; p < 2; p++) {
    assert(tlac_fuzz_reset(p) == TLAC_OK);
    int64_t c = tlac_v_int(tlac_fuzz_cur_var(ix_cnt));
    if (c == 0) saw_init0 = 1;
    if (c == 1) saw_init1 = 1;
  }
  assert(saw_init0 && saw_init1);

  int saw_push = 0, saw_pop = 0, saw_flip = 0;
  uint64_t heap_after_warmup = 0;
  for (int iter = 0; iter < 100000; iter++) {
    assert(tlac_fuzz_reset(next_u64()) == TLAC_OK);
    for (int step = 0; step < 20; step++) {
      assert(tlac_fuzz_enumerate_next() == TLAC_OK);
      size_t n = tlac_fuzz_next_count();
      assert(n > 0);
      size_t pick = (size_t)(next_u64() % n);
      const char *aname = tlac_fuzz_succ_act_name(pick);
      assert(aname && aname[0] != 0);
      if (strcmp(aname, "Push") == 0) saw_push = 1;
      if (strcmp(aname, "Pop") == 0) saw_pop = 1;
      if (strcmp(aname, "Flip") == 0) saw_flip = 1;
      tlac_v srec = tlac_fuzz_succ_var(pick, ix_rec);
      assert(tlac_v_kind(srec) == TLAC_K_FCN);
      tlac_v fv = 0;
      assert(tlac_v_rec_get(srec, "tag", &fv));
      assert(tlac_v_kind(fv) == TLAC_K_STR);
      const char *ts = tlac_v_str(fv);
      assert(strcmp(ts, "a") == 0 || strcmp(ts, "b") == 0);
      assert(tlac_fuzz_select_next(pick) == TLAC_OK);
      assert(strcmp(tlac_fuzz_last_act_name(), aname) == 0);
      if (iter < 5 && step < 5) {
        tlac_v cur_fn = tlac_fuzz_cur_var(ix_fn);
        tlac_v out = 0;
        assert(tlac_v_fcn_get_int(cur_fn, 1, &out));
        assert(tlac_v_kind(out) == TLAC_K_INT);
        char fmt[128];
        size_t fl = tlac_v_format(tlac_fuzz_cur_var(ix_items), fmt, sizeof(fmt));
        assert(fl > 0 && fmt[0] == '{');
      }
    }
    if (iter == 100) heap_after_warmup = tlac_fuzz_heap_bytes();
  }
  assert(saw_push && saw_pop && saw_flip);
  uint64_t heap_end = tlac_fuzz_heap_bytes();
  if (heap_end != heap_after_warmup) {
    fprintf(stderr, "heap grew: warmup=%llu end=%llu\n", (unsigned long long)heap_after_warmup, (unsigned long long)heap_end);
    return 1;
  }
  printf("rich ok: 100000 iters (2000000 steps), heap=%llu bytes (0 growth)\n", (unsigned long long)heap_end);

  rich_bfs_ctx bctx = {ix_cnt, 0, 0, 0, 0, 0};
  tlac_bfs_opts bopts = {120, 4, 0, TLAC_BFS_MIN_EDGE_COVER};
  tlac_bfs_stats bst;
  assert(tlac_bfs_replay(&bopts, rich_bfs_reset, rich_bfs_step, &bctx, &bst) == TLAC_OK);
  assert(bst.states == 30 && bst.edges == 56);
  assert(bst.edges > 0 && bst.behaviours == bctx.resets && bst.steps == bctx.steps);
  assert(bctx.saw_push && bctx.saw_pop && bctx.saw_flip);
  uint64_t heap_bfs1 = tlac_fuzz_heap_bytes();
  tlac_fuzz_stats_enable(1);
  rich_bfs_ctx bctx2 = {ix_cnt, 0, 0, 0, 0, 0};
  tlac_bfs_stats bst2;
  assert(tlac_bfs_replay(&bopts, rich_bfs_reset, rich_bfs_step, &bctx2, &bst2) == TLAC_OK);
  assert(bst2.states == bst.states && bst2.edges == bst.edges && bst2.steps == bst.steps);
  assert(tlac_fuzz_heap_bytes() == heap_bfs1);
  assert(tlac_fuzz_nactions() == 3);
  uint64_t sum_edges = 0;
  for (int a = 0; a < tlac_fuzz_nactions(); a++) {
    tlac_act_stat as;
    assert(tlac_fuzz_stats_get(a, &as));
    assert(as.hits > 0 && as.edges > 0 && as.pairs > 0 && as.max_branch == 1);
    sum_edges += as.edges;
  }
  assert(sum_edges == bst2.edges);
  tlac_fuzz_stats_enable(0);
  rich_bfs_ctx mectx = {ix_cnt, 0, 0, 0, 0, 0};
  tlac_bfs_opts meopts = {0, 0, 5, TLAC_BFS_ALL_EDGES};
  tlac_bfs_stats mest;
  assert(tlac_bfs_replay(&meopts, rich_bfs_reset, rich_bfs_step, &mectx, &mest) == TLAC_OK);
  assert(mest.edges == 5 && mest.truncated == 1 && mest.states <= 7 && mest.behaviours == 5);
  printf("rich bfs ok: states=%zu edges=%zu behaviours=%zu steps=%zu truncated=%d\n",
         bst.states, bst.edges, bst.behaviours, bst.steps, bst.truncated);
  run_rich_parallel(ix_cnt);
  return 0;
}

typedef struct {
  size_t resets;
  size_t steps;
  int saw_push;
  int saw_pop;
  int saw_flip;
} par_counts;

typedef struct {
  int ix_cnt;
  par_counts n;
  int fail_cnt;
  int skip_init;
  int skip_on_pop;
} par_bfs_ctx;

static int par_bfs_reset(void *p, size_t init_idx) {
  par_bfs_ctx *c = (par_bfs_ctx *)p;
  int64_t v = tlac_v_int(tlac_fuzz_cur_var(c->ix_cnt));
  assert(v == 0 || v == 1);
  c->n.resets++;
  if (c->skip_init >= 0 && (int)init_idx == c->skip_init) return TLAC_BFS_CB_SKIP;
  return TLAC_BFS_CB_OK;
}

static int par_bfs_step(void *p, const char *act, size_t step_idx, size_t succ_idx) {
  par_bfs_ctx *c = (par_bfs_ctx *)p;
  (void)succ_idx;
  assert(step_idx >= 1);
  assert(act && act[0] != 0);
  if (strcmp(act, "Push") == 0) c->n.saw_push = 1;
  if (strcmp(act, "Pop") == 0) c->n.saw_pop = 1;
  if (strcmp(act, "Flip") == 0) c->n.saw_flip = 1;
  int64_t v = tlac_v_int(tlac_fuzz_cur_var(c->ix_cnt));
  assert(v >= 0 && v <= 6);
  c->n.steps++;
  if (c->skip_on_pop && strcmp(act, "Pop") == 0) return TLAC_BFS_CB_SKIP;
  if (c->fail_cnt >= 0 && v == c->fail_cnt) {
    fprintf(stderr, "mismatch at step=%zu act=%s cnt=%lld\n", step_idx, act, (long long)v);
    return TLAC_BFS_CB_STOP;
  }
  return TLAC_BFS_CB_OK;
}

static size_t par_save(void *p, void **buf) {
  par_bfs_ctx *c = (par_bfs_ctx *)p;
  *buf = malloc(sizeof(par_counts));
  assert(*buf);
  memcpy(*buf, &c->n, sizeof(par_counts));
  return sizeof(par_counts);
}

static int par_merge(void *p, const void *buf, size_t len) {
  par_bfs_ctx *c = (par_bfs_ctx *)p;
  if (len != sizeof(par_counts)) return 1;
  par_counts o;
  memcpy(&o, buf, sizeof(o));
  c->n.resets += o.resets;
  c->n.steps += o.steps;
  c->n.saw_push |= o.saw_push;
  c->n.saw_pop |= o.saw_pop;
  c->n.saw_flip |= o.saw_flip;
  return 0;
}

static void par_init(par_bfs_ctx *c, int ix_cnt, int fail_cnt, int skip_init, int skip_on_pop) {
  memset(c, 0, sizeof(*c));
  c->ix_cnt = ix_cnt;
  c->fail_cnt = fail_cnt;
  c->skip_init = skip_init;
  c->skip_on_pop = skip_on_pop;
}

static int par_run(const tlac_bfs_opts *o, par_bfs_ctx *c, const char *jobs, tlac_bfs_stats *st) {
  tlac_bfs_opts m = *o;
  m.save = par_save;
  m.merge = par_merge;
  setenv("TLAC_BFS_JOBS", jobs, 1);
  int rc = tlac_bfs_replay(&m, par_bfs_reset, par_bfs_step, c, st);
  unsetenv("TLAC_BFS_JOBS");
  return rc;
}

static size_t capture_mismatch_stderr(const tlac_bfs_opts *opts, par_bfs_ctx *c, const char *jobs_str,
                                      tlac_bfs_stats *st, char *out, size_t cap) {
  int pfd[2];
  assert(pipe(pfd) == 0);
  fflush(stderr);
  int saved_err = dup(STDERR_FILENO);
  assert(saved_err >= 0);
  assert(dup2(pfd[1], STDERR_FILENO) >= 0);
  close(pfd[1]);
  int rc = par_run(opts, c, jobs_str, st);
  fflush(stderr);
  assert(dup2(saved_err, STDERR_FILENO) >= 0);
  close(saved_err);
  assert(rc == TLAC_BFS_CB_STOP);
  size_t got = 0;
  for (;;) {
    ssize_t n = read(pfd[0], out + got, cap - 1 - got);
    if (n <= 0) break;
    got += (size_t)n;
    if (got >= cap - 1) break;
  }
  close(pfd[0]);
  out[got] = 0;
  return got;
}

static void same_counts(const par_bfs_ctx *a, const par_bfs_ctx *b) {
  assert(a->n.resets == b->n.resets && a->n.steps == b->n.steps);
  assert(a->n.saw_push == b->n.saw_push && a->n.saw_pop == b->n.saw_pop && a->n.saw_flip == b->n.saw_flip);
}

static void run_rich_parallel(int ix_cnt) {
  par_bfs_ctx c1, c4;
  int modes[2] = {TLAC_BFS_MIN_EDGE_COVER, TLAC_BFS_ALL_EDGES};
  for (int mi = 0; mi < 2; mi++) {
    tlac_bfs_opts opts = {120, 4, 0, modes[mi], NULL, NULL};
    tlac_bfs_stats st1, st4;
    par_init(&c1, ix_cnt, -1, -1, 0);
    assert(par_run(&opts, &c1, "1", &st1) == TLAC_OK);
    assert(st1.states == 30 && st1.edges == 56);
    assert(c1.n.resets == st1.behaviours && c1.n.steps == st1.steps);
    par_init(&c4, ix_cnt, -1, -1, 0);
    assert(par_run(&opts, &c4, "4", &st4) == TLAC_OK);
    assert(st4.states == st1.states && st4.edges == st1.edges);
    assert(st4.behaviours == st1.behaviours && st4.skipped_behaviours == st1.skipped_behaviours);
    assert(st4.steps == st1.steps && st4.max_depth_reached == st1.max_depth_reached);
    assert(st4.truncated == st1.truncated);
    same_counts(&c1, &c4);
    assert(c4.n.saw_push && c4.n.saw_pop && c4.n.saw_flip);
    tlac_bfs_stats stn;
    par_bfs_ctx cn;
    par_init(&cn, ix_cnt, -1, -1, 0);
    setenv("TLAC_BFS_JOBS", "4", 1);
    assert(tlac_bfs_replay(&opts, par_bfs_reset, par_bfs_step, &cn, &stn) == TLAC_OK);
    unsetenv("TLAC_BFS_JOBS");
    same_counts(&c1, &cn);
  }

  tlac_bfs_opts fopts = {120, 4, 0, TLAC_BFS_MIN_EDGE_COVER, NULL, NULL};
  tlac_bfs_stats f1, f4;
  char e1[1024], e4[1024];
  par_init(&c1, ix_cnt, 3, -1, 0);
  size_t n1 = capture_mismatch_stderr(&fopts, &c1, "1", &f1, e1, sizeof(e1));
  par_init(&c4, ix_cnt, 3, -1, 0);
  size_t n4 = capture_mismatch_stderr(&fopts, &c4, "4", &f4, e4, sizeof(e4));
  assert(f4.status == TLAC_BFS_CB_STOP);
  assert(f4.behaviours == f1.behaviours && f4.steps == f1.steps);
  assert(n1 > 0 && n4 == n1 && memcmp(e1, e4, n1) == 0);
  same_counts(&c1, &c4);

  tlac_bfs_stats sk1, sk4;
  par_init(&c1, ix_cnt, -1, 1, 1);
  assert(par_run(&fopts, &c1, "1", &sk1) == TLAC_OK);
  assert(sk1.skipped_behaviours > 0);
  par_init(&c4, ix_cnt, -1, 1, 1);
  assert(par_run(&fopts, &c4, "4", &sk4) == TLAC_OK);
  assert(sk4.behaviours == sk1.behaviours && sk4.skipped_behaviours == sk1.skipped_behaviours);
  assert(sk4.steps == sk1.steps);
  same_counts(&c1, &c4);

  tlac_bfs_opts tiny = {2, 1, 0, TLAC_BFS_MIN_EDGE_COVER, NULL, NULL};
  tlac_bfs_stats t1, t8;
  par_init(&c1, ix_cnt, -1, -1, 0);
  assert(par_run(&tiny, &c1, "1", &t1) == TLAC_OK);
  par_init(&c4, ix_cnt, -1, -1, 0);
  assert(par_run(&tiny, &c4, "8", &t8) == TLAC_OK);
  assert(t8.behaviours == t1.behaviours && t8.steps == t1.steps);
  same_counts(&c1, &c4);

  tlac_bfs_stats s_all, s_sum;
  memset(&s_sum, 0, sizeof(s_sum));
  par_init(&c1, ix_cnt, -1, -1, 0);
  assert(tlac_bfs_replay(&fopts, par_bfs_reset, par_bfs_step, &c1, &s_all) == TLAC_OK);
  par_init(&c4, ix_cnt, -1, -1, 0);
  for (int si = 0; si < 4; si++) {
    char sbuf[16];
    snprintf(sbuf, sizeof(sbuf), "%d/4", si);
    setenv("TLAC_BFS_SHARD", sbuf, 1);
    tlac_bfs_stats sp;
    assert(tlac_bfs_replay(&fopts, par_bfs_reset, par_bfs_step, &c4, &sp) == TLAC_OK);
    s_sum.behaviours += sp.behaviours;
    s_sum.skipped_behaviours += sp.skipped_behaviours;
    s_sum.steps += sp.steps;
  }
  unsetenv("TLAC_BFS_SHARD");
  assert(s_sum.behaviours == s_all.behaviours && s_sum.steps == s_all.steps && s_sum.skipped_behaviours == s_all.skipped_behaviours);
  same_counts(&c1, &c4);

  tlac_bfs_opts full = {0, 0, 0, TLAC_BFS_MIN_EDGE_COVER, NULL, NULL};
  tlac_bfs_stats fs1, fs4;
  par_init(&c1, ix_cnt, -1, -1, 0);
  assert(par_run(&full, &c1, "1", &fs1) == TLAC_OK);
  assert(fs1.states == 1014 && fs1.edges == 2800 && fs1.truncated == 0);
  par_init(&c4, ix_cnt, -1, -1, 0);
  tlac_fuzz_stats_enable(1);
  assert(par_run(&full, &c4, "4", &fs4) == TLAC_OK);
  assert(fs4.states == 1014 && fs4.edges == 2800 && fs4.behaviours == fs1.behaviours && fs4.steps == fs1.steps);
  same_counts(&c1, &c4);
  uint64_t sum_edges = 0;
  for (int a = 0; a < tlac_fuzz_nactions(); a++) {
    tlac_act_stat as;
    assert(tlac_fuzz_stats_get(a, &as));
    sum_edges += as.edges;
  }
  assert(sum_edges == 2800);
  tlac_fuzz_stats_enable(0);
  printf("rich bfs parallel ok: jobs=4 exact match (min+all+mismatch+skip+tiny+shard+full)\n");
}

static atomic_int mt_stop;

static void *mt_idle_thread(void *arg) {
  (void)arg;
  while (!atomic_load(&mt_stop)) usleep(1000);
  return NULL;
}

static int run_rich_mt(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  int ix_cnt = tlac_fuzz_var_index("cnt");
  assert(ix_cnt >= 0);
  tlac_bfs_opts first = {0, 0, 0, TLAC_BFS_MIN_EDGE_COVER, NULL, NULL};
  par_bfs_ctx ca;
  par_init(&ca, ix_cnt, -1, -1, 0);
  tlac_bfs_stats sa;
  assert(par_run(&first, &ca, "1", &sa) == TLAC_OK);
  assert(sa.states == 1014 && ca.n.resets == sa.behaviours);
  printf("rich mt marker\n");
  fflush(stdout);
  tlac_bfs_opts opts = {120, 4, 0, TLAC_BFS_ALL_EDGES, NULL, NULL};
  par_bfs_ctx c1, c4;
  tlac_bfs_stats st1, st4;
  pthread_t th;
  atomic_store(&mt_stop, 0);
  assert(pthread_create(&th, NULL, mt_idle_thread, NULL) == 0);
  par_init(&c4, ix_cnt, -1, -1, 0);
  assert(par_run(&opts, &c4, "4", &st4) == TLAC_OK);
  atomic_store(&mt_stop, 1);
  pthread_join(th, NULL);
  par_init(&c1, ix_cnt, -1, -1, 0);
  assert(par_run(&opts, &c1, "1", &st1) == TLAC_OK);
  assert(st1.states == 30 && st1.edges == 56);
  assert(st4.states == st1.states && st4.edges == st1.edges && st4.behaviours == st1.behaviours && st4.steps == st1.steps);
  same_counts(&c1, &c4);
  assert(c4.n.resets == st1.behaviours && c4.n.steps == st1.steps);
  printf("rich bfs mt-reexec ok: states=%zu edges=%zu behaviours=%zu steps=%zu\n",
         st4.states, st4.edges, st4.behaviours, st4.steps);
  return 0;
}

static int inv_par_step(void *p, const char *act, size_t step_idx, size_t succ_idx) {
  (void)p; (void)act; (void)step_idx; (void)succ_idx;
  if (tlac_v_int(tlac_fuzz_cur_var(0)) == 2 && tlac_fuzz_enumerate_next() == TLAC_ERR_INV) return TLAC_BFS_CB_STOP;
  return TLAC_BFS_CB_OK;
}

static size_t none_save(void *p, void **buf) { (void)p; *buf = NULL; return 0; }
static int none_merge(void *p, const void *buf, size_t len) { (void)p; (void)buf; (void)len; return 0; }

static int run_inv_par(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  tlac_bfs_opts opts = {0, 2, 0, TLAC_BFS_ALL_EDGES, none_save, none_merge};
  const char *jobs[2] = {"1", "4"};
  for (int j = 0; j < 2; j++) {
    setenv("TLAC_BFS_JOBS", jobs[j], 1);
    tlac_bfs_stats st;
    int rc = tlac_bfs_replay(&opts, NULL, inv_par_step, NULL, &st);
    unsetenv("TLAC_BFS_JOBS");
    assert(rc == TLAC_BFS_CB_STOP);
    assert(st.states == 3 && st.truncated == 1);
    const tlac_fuzz_err *e = tlac_fuzz_last_error();
    assert(e->status == TLAC_ERR_INV && e->prop_name && strcmp(e->prop_name, "Small") == 0);
  }
  printf("inv parallel ok: last error crosses the worker boundary\n");
  return 0;
}

#ifdef __linux__
static int pdeathsig_reset(void *p, size_t init_idx) {
  (void)p;
  (void)init_idx;
  const char *pf = getenv("TLAC_TEST_PID_FILE");
  if (pf && *pf) {
    int fd = open(pf, O_WRONLY | O_APPEND | O_CREAT, 0600);
    if (fd >= 0) {
      char buf[64];
      int n = snprintf(buf, sizeof(buf), "%ld %d\n", (long)getpid(), getenv("TLAC_BFS_PARENT_PID") != NULL ? 1 : 0);
      if (n > 0) {
        ssize_t wr = write(fd, buf, (size_t)n);
        (void)wr;
      }
      close(fd);
    }
  }
  for (;;) pause();
  return TLAC_BFS_CB_OK;
}

static int pdeathsig_step(void *p, const char *act, size_t step_idx, size_t succ_idx) {
  (void)p;
  (void)act;
  (void)step_idx;
  (void)succ_idx;
  return TLAC_BFS_CB_OK;
}

static int run_pdeathsig_worker(int use_mt) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  tlac_bfs_opts opts = {120, 4, 0, TLAC_BFS_MIN_EDGE_COVER, none_save, none_merge};
  tlac_bfs_stats st;
  pthread_t th;
  if (use_mt) {
    atomic_store(&mt_stop, 0);
    assert(pthread_create(&th, NULL, mt_idle_thread, NULL) == 0);
  }
  setenv("TLAC_BFS_JOBS", "4", 1);
  (void)tlac_bfs_replay(&opts, pdeathsig_reset, pdeathsig_step, NULL, &st);
  unsetenv("TLAC_BFS_JOBS");
  if (use_mt) {
    atomic_store(&mt_stop, 1);
    pthread_join(th, NULL);
  }
  return 0;
}

static void run_pdeathsig_case(const char *exe, const char *mode, int expect_reexec) {
  const char *td = getenv("TMPDIR");
  if (!td || !*td) td = "/tmp";
  char tmpl[512];
  int tn = snprintf(tmpl, sizeof(tmpl), "%s/tlac_pdeathsig_XXXXXX", td);
  assert(tn > 0 && (size_t)tn < sizeof(tmpl));
  int tfd = mkstemp(tmpl);
  assert(tfd >= 0);
  close(tfd);
  setenv("TLAC_TEST_PID_FILE", tmpl, 1);

  pid_t parent = fork();
  assert(parent >= 0);
  if (parent == 0) {
    execl(exe, exe, mode, (char *)NULL);
    _exit(127);
  }

  pid_t wpids[4] = {0, 0, 0, 0};
  int count = 0;
  for (int iter = 0; iter < 500; iter++) {
    FILE *f = fopen(tmpl, "r");
    count = 0;
    if (f) {
      long p = 0;
      int rx = -1;
      while (count < 4 && fscanf(f, "%ld %d", &p, &rx) == 2) {
        assert(p > 1 && (pid_t)p != parent);
        assert(rx == expect_reexec);
        int dup = 0;
        for (int j = 0; j < count; j++) {
          if (wpids[j] == (pid_t)p) dup = 1;
        }
        if (!dup) wpids[count++] = (pid_t)p;
      }
      fclose(f);
    }
    if (count == 4) break;
    usleep(20000);
  }
  unlink(tmpl);
  unsetenv("TLAC_TEST_PID_FILE");

  if (count != 4) {
    kill(parent, SIGKILL);
    for (int i = 0; i < count; i++) kill(wpids[i], SIGKILL);
    int ws = 0;
    while (waitpid(parent, &ws, 0) < 0 && errno == EINTR) {}
    fprintf(stderr, "pdeathsig %s: expected 4 workers, saw %d\n", mode, count);
    abort();
  }

  for (int i = 0; i < 4; i++) {
    assert(kill(wpids[i], 0) == 0);
  }

  assert(kill(parent, SIGKILL) == 0);
  int ws = 0;
  while (waitpid(parent, &ws, 0) < 0 && errno == EINTR) {}
  assert(WIFSIGNALED(ws) && WTERMSIG(ws) == SIGKILL);

  int alive = 4;
  for (int iter = 0; iter < 250; iter++) {
    alive = 0;
    for (int i = 0; i < 4; i++) {
      if (kill(wpids[i], 0) == 0 || errno != ESRCH) alive++;
    }
    if (alive == 0) break;
    usleep(20000);
  }
  if (alive != 0) {
    for (int i = 0; i < 4; i++) kill(wpids[i], SIGKILL);
    fprintf(stderr, "pdeathsig %s: %d orphan workers alive after parent SIGKILL\n", mode, alive);
    abort();
  }
  printf("rich bfs pdeathsig ok (%s): 4 workers died promptly after parent SIGKILL (0 orphans)\n", mode);
}

static int run_pdeathsig(const char *exe) {
  run_pdeathsig_case(exe, "pdeathsig_st", 0);
  run_pdeathsig_case(exe, "pdeathsig_mt", 1);
  return 0;
}
#endif

static int run_pack(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_init_count() == 2);
  int ix_x = tlac_fuzz_var_index("x");
  assert(ix_x >= 0);
  tlac_bfs_opts full = {0, 0, 0, TLAC_BFS_ALL_EDGES, NULL, NULL};
  tlac_bfs_stats st;
  assert(tlac_bfs_replay(&full, NULL, NULL, NULL, &st) == TLAC_OK);
  assert(st.states == 24 && st.edges == 72 && st.truncated == 0);
  int seen[3] = {0, 0, 0};
  for (int iter = 0; iter < 2000; iter++) {
    assert(tlac_fuzz_reset(next_u64()) == TLAC_OK);
    for (int step = 0; step < 4; step++) {
      assert(tlac_fuzz_enumerate_next() == TLAC_OK);
      size_t n = tlac_fuzz_next_count();
      assert(n == 4);
      for (size_t i = 0; i < n; i++) {
        char b[32];
        tlac_v_format(tlac_fuzz_succ_var(i, ix_x), b, sizeof(b));
        assert(strcmp(b, "0") == 0 || strcmp(b, "7") == 0 || strcmp(b, "m1") == 0);
      }
      assert(tlac_fuzz_select_next((size_t)(next_u64() % n)) == TLAC_OK);
      char b[32];
      tlac_v_format(tlac_fuzz_cur_var(ix_x), b, sizeof(b));
      if (strcmp(b, "0") == 0) seen[0] = 1;
      else if (strcmp(b, "7") == 0) seen[1] = 1;
      else if (strcmp(b, "m1") == 0) seen[2] = 1;
      else assert(0);
    }
  }
  assert(seen[0] && seen[1] && seen[2]);
  printf("pack ok: states=%zu edges=%zu\n", st.states, st.edges);
  return 0;
}

static int run_lazy(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_init_count() == 1);
  int ix_cnt = tlac_fuzz_var_index("cnt");
  int ix_f = tlac_fuzz_var_index("f");
  int ix_r = tlac_fuzz_var_index("r");
  assert(ix_cnt >= 0 && ix_f >= 0 && ix_r >= 0);
  uint64_t heap_after_warmup = 0;
  for (int iter = 0; iter < 500; iter++) {
    assert(tlac_fuzz_reset(0) == TLAC_OK);
    for (int step = 0; step < 4; step++) {
      assert(tlac_fuzz_enumerate_next() == TLAC_OK);
      assert(tlac_fuzz_next_count() == 1);
      tlac_v sf = tlac_fuzz_succ_var(0, ix_f);
      tlac_v sr = tlac_fuzz_succ_var(0, ix_r);
      assert(tlac_v_kind(sf) == TLAC_K_FCN && tlac_v_kind(sr) == TLAC_K_FCN);
      tlac_v ra = 0, rb = 0;
      assert(tlac_v_rec_get(sr, "a", &ra) && tlac_v_kind(ra) == TLAC_K_FCN);
      assert(tlac_v_rec_get(sr, "b", &rb) && tlac_v_int(rb) == step + 2);
      assert(tlac_fuzz_select_next(0) == TLAC_OK);
      assert(tlac_v_int(tlac_fuzz_cur_var(ix_cnt)) == step + 1);
      tlac_v cr = tlac_fuzz_cur_var(ix_r);
      assert(tlac_v_rec_get(cr, "b", &rb) && tlac_v_int(rb) == step + 2);
      if (iter == 0) {
        char buf[256];
        assert(tlac_v_format(tlac_fuzz_cur_var(ix_f), buf, sizeof(buf)) > 0);
      }
    }
    if (iter == 50) heap_after_warmup = tlac_fuzz_heap_bytes();
  }
  assert(tlac_fuzz_heap_bytes() == heap_after_warmup);
  tlac_bfs_opts opts = {0, 0, 0, TLAC_BFS_ALL_EDGES, none_save, none_merge};
  const char *jobs[2] = {"1", "4"};
  for (int j = 0; j < 2; j++) {
    tlac_bfs_stats st;
    setenv("TLAC_BFS_JOBS", jobs[j], 1);
    assert(tlac_bfs_replay(&opts, NULL, NULL, NULL, &st) == TLAC_OK);
    unsetenv("TLAC_BFS_JOBS");
    assert(st.states == 5 && st.edges == 4 && st.truncated == 0);
  }
  printf("lazy ok: 500 iters (2000 steps), bfs states=5 edges=4, heap=%llu bytes (0 growth)\n",
         (unsigned long long)heap_after_warmup);
  return 0;
}

static int run_typed(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_init_count() == 1);
  int ix_cnt = tlac_fuzz_var_index("cnt");
  int ix_flag = tlac_fuzz_var_index("flag");
  int ix_mode = tlac_fuzz_var_index("mode");
  int ix_bits = tlac_fuzz_var_index("bits");
  int ix_pk = tlac_fuzz_var_index("pk");
  int ix_big = tlac_fuzz_var_index("big");
  int ix_f = tlac_fuzz_var_index("f");
  int ix_r = tlac_fuzz_var_index("r");
  assert(ix_cnt >= 0 && ix_flag >= 0 && ix_mode >= 0 && ix_bits >= 0 &&
         ix_pk >= 0 && ix_big >= 0 && ix_f >= 0 && ix_r >= 0);
  int saw_m1 = 0, saw_big = 0, saw_bits4 = 0;
  uint64_t heap_after_warmup = 0;
  for (int iter = 0; iter < 500; iter++) {
    assert(tlac_fuzz_reset(0) == TLAC_OK);
    for (int step = 0; step < 12; step++) {
      assert(tlac_fuzz_enumerate_next() == TLAC_OK);
      size_t n = tlac_fuzz_next_count();
      assert(n >= 1 && n <= 2);
      size_t pick = (size_t)(next_u64() % n);
      tlac_v sf = tlac_fuzz_succ_var(pick, ix_f);
      tlac_v sr = tlac_fuzz_succ_var(pick, ix_r);
      assert(tlac_v_kind(sf) == TLAC_K_FCN && tlac_v_kind(sr) == TLAC_K_FCN);
      tlac_v ra = 0, rb = 0;
      assert(tlac_v_rec_get(sr, "a", &ra) && tlac_v_kind(ra) == TLAC_K_FCN);
      assert(tlac_v_rec_get(sr, "b", &rb) && tlac_v_kind(rb) == TLAC_K_INT);
      assert(tlac_fuzz_select_next(pick) == TLAC_OK);
      int64_t c = tlac_v_int(tlac_fuzz_cur_var(ix_cnt));
      int fl = tlac_v_bool(tlac_fuzz_cur_var(ix_flag));
      const char *ms = tlac_v_str(tlac_fuzz_cur_var(ix_mode));
      assert(c >= 0 && c <= 4);
      assert((fl && strcmp(ms, "b") == 0) || (!fl && strcmp(ms, "a") == 0));
      size_t blen = tlac_v_len(tlac_fuzz_cur_var(ix_bits));
      assert((int64_t)blen == c);
      if (blen == 4) saw_bits4 = 1;
      char pbuf[32];
      tlac_v_format(tlac_fuzz_cur_var(ix_pk), pbuf, sizeof(pbuf));
      assert(strcmp(pbuf, "0") == 0 || strcmp(pbuf, "7") == 0 || strcmp(pbuf, "m1") == 0);
      if (strcmp(pbuf, "m1") == 0) saw_m1 = 1;
      int64_t bg = tlac_v_int(tlac_fuzz_cur_var(ix_big));
      assert(bg == 0 || bg == 2147483647ll);
      if (bg == 2147483647ll) saw_big = 1;
    }
    if (iter == 50) heap_after_warmup = tlac_fuzz_heap_bytes();
  }
  assert(saw_m1 && saw_big && saw_bits4);
  assert(tlac_fuzz_heap_bytes() == heap_after_warmup);
  tlac_bfs_opts opts = {0, 0, 0, TLAC_BFS_ALL_EDGES, none_save, none_merge};
  const char *jobs[2] = {"1", "4"};
  for (int j = 0; j < 2; j++) {
    tlac_bfs_stats st;
    setenv("TLAC_BFS_JOBS", jobs[j], 1);
    assert(tlac_bfs_replay(&opts, NULL, NULL, NULL, &st) == TLAC_OK);
    unsetenv("TLAC_BFS_JOBS");
    assert(st.states == 15 && st.edges == 25 && st.truncated == 0);
  }
  printf("typed ok: 500 iters (6000 steps), bfs states=15 edges=25, heap=%llu bytes (0 growth)\n",
         (unsigned long long)heap_after_warmup);
  return 0;
}

static int run_inv(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_reset(0) == TLAC_OK);
  int hit = 0;
  for (int i = 0; i < 20; i++) {
    int rc = tlac_fuzz_step(0);
    if (rc == TLAC_ERR_INV) {
      const tlac_fuzz_err *e = tlac_fuzz_last_error();
      assert(e->status == TLAC_ERR_INV);
      assert(e->prop_name && strcmp(e->prop_name, "Small") == 0);
      hit = 1;
      break;
    }
    assert(rc == TLAC_OK);
  }
  assert(hit);
  printf("inv ok: caught %s\n", tlac_fuzz_last_error()->prop_name);
  tlac_bfs_stats bst;
  assert(tlac_bfs_replay(NULL, NULL, NULL, NULL, &bst) == TLAC_ERR_INV);
  assert(bst.status == TLAC_ERR_INV);
  return 0;
}

static int run_act(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_reset(0) == TLAC_OK);
  int rc = tlac_fuzz_enumerate_next();
  assert(rc == TLAC_ERR_ACT);
  const tlac_fuzz_err *e = tlac_fuzz_last_error();
  assert(e->status == TLAC_ERR_ACT);
  assert(e->prop_name && strcmp(e->prop_name, "Monotone") == 0);
  printf("act ok: caught %s\n", e->prop_name);
  tlac_bfs_stats bst;
  assert(tlac_bfs_replay(NULL, NULL, NULL, NULL, &bst) == TLAC_ERR_ACT);
  assert(bst.status == TLAC_ERR_ACT);
  return 0;
}

static int run_deadlock(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_reset(0) == TLAC_OK);
  assert(tlac_fuzz_step(0) == TLAC_OK);
  assert(tlac_fuzz_enumerate_next() == TLAC_ERR_DEADLOCK);
  printf("deadlock ok\n");
  tlac_bfs_stats bst;
  assert(tlac_bfs_replay(NULL, NULL, NULL, NULL, &bst) == TLAC_ERR_DEADLOCK);
  assert(bst.status == TLAC_ERR_DEADLOCK);
  return 0;
}

typedef struct {
  int ix_now;
  size_t resets;
  size_t steps;
} am_bfs_ctx;

static int am_bfs_reset(void *p, size_t init_idx) {
  am_bfs_ctx *c = (am_bfs_ctx *)p;
  assert(init_idx == 0);
  assert(tlac_v_int(tlac_fuzz_cur_var(c->ix_now)) == 1);
  c->resets++;
  return TLAC_BFS_CB_OK;
}

static int am_bfs_step(void *p, const char *act, size_t step_idx, size_t succ_idx) {
  am_bfs_ctx *c = (am_bfs_ctx *)p;
  (void)succ_idx;
  assert(step_idx >= 1);
  assert(act && act[0] != 0);
  assert(tlac_v_int(tlac_fuzz_cur_var(c->ix_now)) >= 1);
  c->steps++;
  return TLAC_BFS_CB_OK;
}

static int run_addrman(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_init_count() == 1);
  assert(tlac_fuzz_nvars() == 15);
  int ix_now = tlac_fuzz_var_index("now");
  int ix_new = tlac_fuzz_var_index("newTbl");
  assert(ix_now >= 0 && ix_new >= 0);

  am_bfs_ctx bctx = {ix_now, 0, 0};
  tlac_bfs_opts bopts = {0, 0, 0, TLAC_BFS_MIN_EDGE_COVER};
  tlac_bfs_stats bst;
  assert(tlac_bfs_replay(&bopts, am_bfs_reset, am_bfs_step, &bctx, &bst) == TLAC_OK);
  assert(bst.states == 95180);
  assert(bst.truncated == 0);
  assert(bst.behaviours == bctx.resets && bst.steps == bctx.steps);
  uint64_t heap_bfs1 = tlac_fuzz_heap_bytes();
  tlac_fuzz_stats_enable(1);
  am_bfs_ctx bctx2 = {ix_now, 0, 0};
  tlac_bfs_stats bst2;
  assert(tlac_bfs_replay(&bopts, am_bfs_reset, am_bfs_step, &bctx2, &bst2) == TLAC_OK);
  assert(bst2.states == bst.states && bst2.edges == bst.edges && bst2.steps == bst.steps);
  assert(tlac_fuzz_heap_bytes() == heap_bfs1);
  assert(tlac_fuzz_nactions() == 12);
  uint64_t sum_am_edges = 0;
  int dead_cnt = 0;
  for (int a = 0; a < tlac_fuzz_nactions(); a++) {
    tlac_act_stat as;
    assert(tlac_fuzz_stats_get(a, &as));
    sum_am_edges += as.edges;
    if (as.hits == 0) dead_cnt++;
  }
  assert(sum_am_edges == bst2.edges);
  assert(dead_cnt == 4);
  tlac_fuzz_stats_enable(0);

  for (int iter = 0; iter < 2000; iter++) {
    assert(tlac_fuzz_reset(0) == TLAC_OK);
    for (int step = 0; step < 30; step++) {
      assert(tlac_fuzz_enumerate_next() == TLAC_OK);
      size_t n = tlac_fuzz_next_count();
      assert(n > 0);
      size_t pick = (size_t)(next_u64() % n);
      const char *aname = tlac_fuzz_succ_act_name(pick);
      assert(aname && aname[0] != 0);
      assert(tlac_fuzz_select_next(pick) == TLAC_OK);
      assert(tlac_v_int(tlac_fuzz_cur_var(ix_now)) >= 1);
      tlac_v nt = tlac_fuzz_cur_var(ix_new);
      tlac_v slot1 = 0;
      assert(tlac_v_fcn_get_int(nt, 1, &slot1));
      assert(tlac_v_int(slot1) >= 0);
    }
  }
  uint64_t heap_end = tlac_fuzz_heap_bytes();
  assert(heap_end == heap_bfs1);
  printf("addrman ok: 2000 iters (60000 steps), bfs states=%zu edges=%zu behaviours=%zu steps=%zu depth=%zu heap=%llu (0 growth)\n",
         bst.states, bst.edges, bst.behaviours, bst.steps, bst.max_depth_reached, (unsigned long long)heap_end);
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  if (strcmp(argv[1], "rich") == 0) return run_rich();
  if (strcmp(argv[1], "rich_mt") == 0) return run_rich_mt();
#ifdef __linux__
  if (strcmp(argv[1], "pdeathsig") == 0) return run_pdeathsig(argv[0]);
  if (strcmp(argv[1], "pdeathsig_st") == 0) return run_pdeathsig_worker(0);
  if (strcmp(argv[1], "pdeathsig_mt") == 0) return run_pdeathsig_worker(1);
#endif
  if (strcmp(argv[1], "inv") == 0) return run_inv();
  if (strcmp(argv[1], "pack") == 0) return run_pack();
  if (strcmp(argv[1], "lazy") == 0) return run_lazy();
  if (strcmp(argv[1], "typed") == 0) return run_typed();
  if (strcmp(argv[1], "inv_par") == 0) return run_inv_par();
  if (strcmp(argv[1], "act") == 0) return run_act();
  if (strcmp(argv[1], "deadlock") == 0) return run_deadlock();
  if (strcmp(argv[1], "addrman") == 0) return run_addrman();
  return 2;
}
