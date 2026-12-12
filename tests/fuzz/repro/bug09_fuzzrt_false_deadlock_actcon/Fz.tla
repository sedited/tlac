---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
VARIABLES x1
vars == <<x1>>
Init == x1 = 0
A1 == x1' = 1
Next == A1
ActConstr == x1' = 2
Spec == Init /\ [][Next]_vars
====
