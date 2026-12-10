# tlac

Compiles a TLA+ spec and TLC config to a native checker with TLC's verdicts and distinct state counts. Experimental;
TLC is the reference.

    ./fetch-tlc.sh
    ./tlac.sh <specdir> <Module> <config> [cap s]
    just test

`TLAC_THREADS`, `TLAC_MEMSTATS=1`, `TLAC_MAX=Def1,Def2` (maximum of each integer state definition, with a shortest
trace). Unsupported constructs exit with code 4 and the reason.
`TLAC_DISK=<dir>` keeps the visited states on disk in `<dir>`, safety checking only; `TLAC_DISK_MEM=<GB>` (default 4) bounds its buffers.
`just fuzz [n] [seed]` checks n generated specs against TLC and shrinks each divergence into `out/fuzz/findings`.
`TLAC_ORACLE=n` checks about n random reachable states against TLC's evaluator; a mismatch exits with code 7.

`tests/tlc.sh <module> <config>` prints TLC's row for `tests/expect.tsv`. Configs where tlac knowingly differs from TLC are in
`tests/known-mismatch.tsv`.
