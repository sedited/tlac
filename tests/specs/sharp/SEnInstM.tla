---- MODULE SEnInstM ----
EXTENDS Integers
VARIABLE v
ADisj == (v' = 1 \/ v' = 2) /\ v' > 0
AConj == v' = 1 /\ v' > 0
EnDisj(x) == ENABLED (x' = 1 /\ ADisj)
EnConj(x) == ENABLED (x' = 1 /\ AConj)
====
