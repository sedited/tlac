#include "fuzz_rt.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t rng_state = 0x123456789abcdef0ull;

static uint64_t next_u64(void) {
  uint64_t x = rng_state;
  x ^= x << 13;
  x ^= x >> 7;
  x ^= x << 17;
  rng_state = x;
  return x;
}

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
  return 0;
}

static int run_deadlock(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_reset(0) == TLAC_OK);
  assert(tlac_fuzz_step(0) == TLAC_OK);
  assert(tlac_fuzz_enumerate_next() == TLAC_ERR_DEADLOCK);
  printf("deadlock ok\n");
  return 0;
}

static int run_addrman(void) {
  assert(tlac_fuzz_init_model() == TLAC_OK);
  assert(tlac_fuzz_init_count() == 1);
  assert(tlac_fuzz_nvars() == 13);
  int ix_now = tlac_fuzz_var_index("now");
  int ix_new = tlac_fuzz_var_index("newTbl");
  assert(ix_now >= 0 && ix_new >= 0);
  uint64_t heap_after_warmup = 0;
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
    if (iter == 100) heap_after_warmup = tlac_fuzz_heap_bytes();
  }
  uint64_t heap_end = tlac_fuzz_heap_bytes();
  assert(heap_end == heap_after_warmup);
  printf("addrman ok: 2000 iters (60000 steps), heap=%llu bytes (0 growth)\n", (unsigned long long)heap_end);
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 2) return 2;
  if (strcmp(argv[1], "rich") == 0) return run_rich();
  if (strcmp(argv[1], "inv") == 0) return run_inv();
  if (strcmp(argv[1], "act") == 0) return run_act();
  if (strcmp(argv[1], "deadlock") == 0) return run_deadlock();
  if (strcmp(argv[1], "addrman") == 0) return run_addrman();
  return 2;
}
