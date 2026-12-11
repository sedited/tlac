# tlac

Compiles a TLA+ spec and TLC config to a native checker matching TLC's verdicts, distinct state counts, and
counterexample traces, typically 30x-60x faster than TLC.

    nix develop
    just fetch-tlc
    just run <specdir> <Module> <config> [cap s]
    just test

Run `just` for the rest (`fuzz`, `oracle`, `disk`, `determinism`, `mutation`, `bench`). Set `TLAC_THREADS` for worker
threads, and `TLAC_DISK_MEM=<GB>` or `TLAC_DISK=<dir>` to spill visited states to disk for safety checking.
