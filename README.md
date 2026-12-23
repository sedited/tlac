# tlac

`tlac` compiles TLA+ specs and TLC configs to C. It runs as a standalone model checker that matches TLC's verdicts,
distinct state counts, and counterexample traces. It compiles a static C library for
differential checking and fuzzing a real implementation against the models. Typically runs 30x-60x faster than TLC.

`tlac` terminates where it cannot faithfully match TLC, allowing callers to fall back to TLC.
Runtime errors in a spec are replayed through TLC to produce identical error messages.

    nix develop
    just fetch-tlc
    just run <specdir> <Module> <config> [cap s]
    just test

Run `just` for the rest (`check`, `fuzz`, `oracle`, `disk`, `determinism`, `mutation`, `bench`).

`TLAC_MAX` and `TLAC_WORK_ACTION` can be used to find transitions that translate to using peak memory, or maximum runtime
in the modeled code.

## Options

- Checking and build: `TLAC_THREADS` (worker threads, default: online CPUs), `TLAC_DISK=<dir>` and
  `TLAC_DISK_MEM=<GB>` (spill visited states to disk; default 4 GB), `TLAC_BUILD_ONLY=1`, `TLAC_CC_JOBS` (LTO
  partitions, default 8), `TLAC_LTO=1`.
- Library and differential mode: `TLAC_FUZZ_LIB=1` (build `libtlac_model.a` and `fuzz_rt.h`), `TLAC_FUZZ_CFLAGS`
  (extra C flags, e.g. sanitizers), `TLAC_BFS_JOBS` (worker processes for `tlac_bfs_replay`).
- Maximization and work bounds: `TLAC_MAX=<Op1,Op2,...>`, `TLAC_WORK_CYCLE=<WorkOp/CostOp>`,
  `TLAC_WORK_MACRO=<WorkOp:IdlePred>`, `TLAC_WORK_ACTION=<WorkOp[:BurstK]>`, `TLAC_WORK64=1`,
  `TLAC_WORK_ACTION_TRACES=1`.
- Search caps: `TLAC_MAX_STATES=<N>`, `TLAC_MAX_DEPTH=<D>`, `TLAC_TIMEOUT_SEC=<S>`.
- Diagnostics: `TLAC_STATS=1`, `TLAC_DUMP_DOT=<path>`, `TLAC_MEMSTATS=1`.
- Paths, cache, and replay: `TLA2TOOLS`, `TLA_LIBRARY`, `TLA_OUT`, `TLAC_CACHE`, `TLAC_NO_CACHE=1`, `TLAC_NO_DAEMON=1`,
  `TLAC_NO_REPLAY=1`, `TLAC_REPLAY_TIMEOUT` / `TLAC_REPLAY_TIMEOUT_MS` (default 30s).
