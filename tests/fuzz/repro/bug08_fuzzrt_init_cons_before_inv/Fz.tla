---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
VARIABLES x1
vars == <<x1>>
TypeOK == x1 \in BOOLEAN
Init == ((x1 = FALSE))
A1 == UNCHANGED x1
Next == A1
Inv1 == x1
Constr == x1
Spec == Init /\ [][Next]_vars
====
