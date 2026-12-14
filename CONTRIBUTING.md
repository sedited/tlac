# Contributing

Goals, in order:

1. Conform to TLC: same verdicts, distinct state counts (including on failing runs, owned by C) and errors. Where tlac
   cannot match TLC, it refuses (exit 4) rather than guess. Exit 6 is an internal error (C raised where TLC did not).
   On runtime errors, the first error line is TLC's error text from replay, `Error: <msg> (replay unavailable)` when
   replay is disabled or unavailable, or `Error: <msg> (replay timed out)` when replay exceeds its timeout.
2. Faster checking and a smaller memory footprint, never at the expense of 1.

A change must pass `just test`. A new construct or behaviour comes with a spec in `tests/specs` and TLC's result in
`tests/expect.tsv`. A performance or memory change reports `just bench` against master.

Memory per state must not grow. `just bench` fails when a config's bytes per state rise more than 5% over the base;
such a change, or a merged branch that causes it, is not accepted until the footprint is restored.

No comments and as little meta commentary as possible. Anything of the kind that creeps in is removed on the next push.
