---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
VARIABLES x1
vars == <<x1>>
TypeOK == x1 \in {"a", "b", "c"}
Init == x1 = "a"
A1 == x1' = ToString(0) /\ x1' \in {"a", "b", "c"}
Next == A1
Spec == Init /\ [][Next]_vars
====
