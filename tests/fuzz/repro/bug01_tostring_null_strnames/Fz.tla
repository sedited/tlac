---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
VARIABLES x1
vars == <<x1>>
TypeOK == x1 \in {}
Init == ((x1 = <<TRUE, 0>>))
A1 == ((ToString(TRUE) # ToString(TRUE)) /\ (x1' \in {}))
Next == A1
Spec == Init /\ [][Next]_vars
====
