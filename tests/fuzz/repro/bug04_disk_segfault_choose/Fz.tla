---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANTS N, M
VARIABLES x1
vars == <<x1>>
R3[n \in 0..6] == IF n = 0 THEN 1 ELSE n * R3[n - 1]
TypeOK == x1 \in 0..3
Init == ((x1 = 0))
A1 == ((TRUE \/ (ToString(x1 + 1) = ToString(x1 + 2))) /\ (x1' \in 0..3))
Next == A1
ActProp == [][(FALSE /\ (x1 # 3))]_vars
Spec == Init /\ [][Next]_vars
====
