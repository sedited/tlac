# tlac

Compiles a TLA+ spec and TLC config to a native checker with TLC's verdicts and distinct state counts.

Runs about 30x-60x faster than `tlc`, depending on the model and the configuration depth.

    ./fetch-tlc.sh
    ./tlac.sh <specdir> <Module> <config> [cap s]
    just test

`TLAC_THREADS`, `TLAC_MEMSTATS=1`, `TLAC_MAX=Def1,Def2` (maximum of each integer state definition, with a shortest
trace). Unsupported constructs exit with code 4 and the reason.
`TLAC_DISK_MEM=<GB>` keeps the visited states on disk with buffers bounded to that size, safety checking only; the files go to the run's `tmp` directory, or to `TLAC_DISK=<dir>` (which alone enables it with 4 GB).
`just fuzz [n] [seed]` checks n generated specs against TLC and shrinks each divergence into `out/fuzz/findings`.
`TLAC_ORACLE=n` checks about n random reachable states against TLC's evaluator; a mismatch exits with code 7.

`tests/tlc.sh <module> <config>` prints TLC's row for `tests/expect.tsv`. Configs where tlac knowingly differs from TLC are in
`tests/known-mismatch.tsv`.
