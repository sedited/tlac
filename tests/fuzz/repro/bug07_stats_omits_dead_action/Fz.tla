---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
VARIABLES x1
vars == <<x1>>
TypeOK == x1 \in -1..1
Init == ((x1 \in -1..1))
A1 == FALSE
A2 == FALSE
A3 == (\E v6 \in {} : UNCHANGED x1)
A4 == (x1' \in -1..1)
Next == A1 \/ A2 \/ A3 \/ A4
Spec == Init /\ [][Next]_vars
====
