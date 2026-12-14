# tlac

Compiles a TLA+ spec and TLC config to a native checker matching TLC's verdicts, distinct state counts, and
counterexample traces, typically 30x-60x faster than TLC.

    nix develop
    just fetch-tlc
    just run <specdir> <Module> <config> [cap s]
    just test

Run `just` for the rest (`fuzz`, `oracle`, `disk`, `determinism`, `mutation`, `bench`). Set `TLAC_THREADS` for worker
threads, and `TLAC_DISK_MEM=<GB>` or `TLAC_DISK=<dir>` to spill visited states to disk for safety checking.

Exit 4 means tlac refused an unsupported spec; exit 6 is an internal error where C raised on a state where TLC did not.
Distinct state counts (including on failing runs) are owned by C. Runtime errors replay the failing state through TLC
for TLC's error text, falling back to `Error: <msg> (replay unavailable)` (e.g. under `TLAC_NO_REPLAY=1`) or
`Error: <msg> (replay timed out)` (30s default; `TLAC_REPLAY_TIMEOUT` / `TLAC_REPLAY_TIMEOUT_MS`).

Non-empty functions whose domain consists solely of strings are canonicalized as records (`F_REC` / `K_RS`) for O(1)
equality and slab compaction, so mixing `[s \in {"a", "b"} |-> x]` with a different-length non-string-domain function
in one set compares as record-vs-non-record.
