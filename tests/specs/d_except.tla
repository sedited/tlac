---- MODULE d_except ----
EXTENDS Naturals
VARIABLES f, r
Init == f = [a \in {1, 2} |-> [b \in {1, 2} |-> 0]] /\ r = [r |-> [s |-> 0, t |-> 5]]
Next == /\ f' = [f EXCEPT ![1][2] = @ + 1, ![2] = [@ EXCEPT ![1] = @ + 2]]
        /\ r' = [r EXCEPT !.r.s = @ + 1, !.r.t = @ * 2]
Inv == f[1][2] < 3
====
