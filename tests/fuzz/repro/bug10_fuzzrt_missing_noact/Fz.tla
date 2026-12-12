---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANTS M
VARIABLES x2
vars == <<x2>>
TypeOK == x2 \in {0, 65535, 65536}
Init == ((x2 \in {0, 65535, 65536}))
A1 == (\E v5 \in {} : (x2' \in {}))
Next == A1
Spec == Init /\ [][Next]_vars
====
