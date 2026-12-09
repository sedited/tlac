# Contributing

Goals, in order:

1. Conform to TLC: same verdicts, distinct state counts and errors. Where tlac cannot match TLC, it refuses (exit 4)
   rather than guess.
2. Faster checking and a smaller memory footprint, never at the expense of 1.

A change must pass `just test`. A new construct or behaviour comes with a spec in `tests/specs` and TLC's result in
`tests/expect.tsv`. A performance or memory change reports `just bench` against master.

No comments and as little meta commentary as possible. Anything of the kind that creeps in is removed on the next push.
