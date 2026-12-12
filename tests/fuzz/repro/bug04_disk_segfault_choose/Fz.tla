---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANTS N, M
VARIABLES x1
vars == <<x1>>
R3[n \in 0..6] == IF n = 0 THEN 1 ELSE n * R3[n - 1]
TypeOK == x1 \in 0..3
Init == ((x1 = 0))
A1 == ((TRUE \/ (ToString((LET L12 == <<TRUE, 3>> IN [[v13 \in 1..2 |-> 2] EXCEPT ![1] = @, ![2] = @])) = ToString([v14 \in 1..2 |-> 1]))) /\ (x1' \in 0..3))
Next == A1
ActProp == [][(FALSE /\ (x1 # 3))]_vars
Spec == Init /\ [][Next]_vars
====
