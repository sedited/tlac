#ifndef TLAC_FUZZ_RT_H
#define TLAC_FUZZ_RT_H
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef uint32_t tlac_v;

enum {
  TLAC_K_BOOL = 0,
  TLAC_K_INT = 1,
  TLAC_K_STR = 2,
  TLAC_K_SET = 3,
  TLAC_K_FCN = 4,
  TLAC_K_LAZY = 5,
  TLAC_K_MV = 6
};

enum {
  TLAC_OK = 0,
  TLAC_ERR_NO_INIT = 1,
  TLAC_ERR_DEADLOCK = 2,
  TLAC_ERR_INV = 3,
  TLAC_ERR_ACT = 4,
  TLAC_ERR_INITPROP = 5,
  TLAC_ERR_RUNTIME = 6,
  TLAC_ERR_RANGE = 7,
  TLAC_ERR_UNSUPPORTED = 8
};

typedef struct {
  int status;
  int prop_idx;
  const char *prop_name;
  int fail_code;
} tlac_fuzz_err;

int tlac_fuzz_init_model(void);
void tlac_fuzz_set_abort_on_error(int enable);
const tlac_fuzz_err *tlac_fuzz_last_error(void);

size_t tlac_fuzz_init_count(void);
int tlac_fuzz_reset(uint64_t pick);

int tlac_fuzz_enumerate_next(void);
size_t tlac_fuzz_next_count(void);
int tlac_fuzz_select_next(size_t idx);
int tlac_fuzz_step(uint64_t pick);

uint32_t tlac_fuzz_succ_act_seq(size_t idx);
const char *tlac_fuzz_succ_act_name(size_t idx);
uint32_t tlac_fuzz_last_act_seq(void);
const char *tlac_fuzz_last_act_name(void);

int tlac_fuzz_nvars(void);
const char *tlac_fuzz_var_name(int var_idx);
int tlac_fuzz_var_index(const char *name);

int tlac_fuzz_cur_vars(tlac_v *out, int cap);
int tlac_fuzz_succ_vars(size_t succ_idx, tlac_v *out, int cap);
tlac_v tlac_fuzz_cur_var(int var_idx);
tlac_v tlac_fuzz_succ_var(size_t succ_idx, int var_idx);

int tlac_v_kind(tlac_v v);
int tlac_v_bool(tlac_v v);
int64_t tlac_v_int(tlac_v v);
const char *tlac_v_str(tlac_v v);
size_t tlac_v_len(tlac_v v);
tlac_v tlac_v_set_elem(tlac_v s, size_t idx);
tlac_v tlac_v_fcn_key(tlac_v f, size_t idx);
tlac_v tlac_v_fcn_val(tlac_v f, size_t idx);
int tlac_v_fcn_get(tlac_v f, tlac_v key, tlac_v *out);
int tlac_v_fcn_get_int(tlac_v f, int64_t key, tlac_v *out);
int tlac_v_rec_get(tlac_v r, const char *field, tlac_v *out);
int tlac_v_eq(tlac_v a, tlac_v b);
size_t tlac_v_format(tlac_v v, char *buf, size_t cap);

uint64_t tlac_fuzz_heap_bytes(void);

enum {
  TLAC_BFS_MIN_EDGE_COVER = 0,
  TLAC_BFS_ALL_EDGES = 1
};

enum {
  TLAC_BFS_CB_OK = 0,
  TLAC_BFS_CB_SKIP = -1,
  TLAC_BFS_CB_STOP = 1
};

typedef size_t (*tlac_bfs_save_fn)(void *ctx, void **buf);
typedef int (*tlac_bfs_merge_fn)(void *ctx, const void *buf, size_t len);

typedef struct {
  size_t max_states;
  size_t max_depth;
  size_t max_edges;
  int cover_all_edges;
  tlac_bfs_save_fn save;
  tlac_bfs_merge_fn merge;
} tlac_bfs_opts;

typedef struct {
  size_t states;
  size_t edges;
  size_t behaviours;
  size_t skipped_behaviours;
  size_t steps;
  size_t max_depth_reached;
  int truncated;
  int status;
} tlac_bfs_stats;

typedef int (*tlac_bfs_reset_fn)(void *ctx, size_t init_idx);
typedef int (*tlac_bfs_step_fn)(void *ctx, const char *act_name, size_t step_idx, size_t succ_idx);

int tlac_bfs_replay(const tlac_bfs_opts *opts, tlac_bfs_reset_fn on_reset,
                    tlac_bfs_step_fn on_step, void *ctx, tlac_bfs_stats *stats);

typedef struct {
  uint64_t hits;
  uint64_t edges;
  uint64_t pairs;
  uint64_t nondet_pairs;
  uint64_t max_branch;
} tlac_act_stat;

int tlac_fuzz_nactions(void);
const char *tlac_fuzz_action_name(int act_idx);
void tlac_fuzz_stats_enable(int enable);
void tlac_fuzz_stats_reset(void);
int tlac_fuzz_stats_get(int act_idx, tlac_act_stat *out);
void tlac_fuzz_stats_report(FILE *f);

#ifdef __cplusplus
}
#endif
#endif
