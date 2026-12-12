---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANTS N, M
VARIABLES x1
vars == <<x1>>
RECURSIVE R1(_)
R1(n) == IF n <= 0 THEN 1 ELSE n * R1(n - 1)
D2 == (LET L1 == "" IN [v2 \in M |-> "b"])
R3[n \in 0..6] == IF n = 0 THEN 1 ELSE n * R3[n - 1]
TypeOK == x1 \in 0..3
Init == ((x1 = (CHOOSE v3 \in 0..3 : TRUE)))
A1 == ((LET L4 == ((R3[((CHOOSE v5 \in {x1, x1, 2} : TRUE) % 6)] > [<<v6, v7>> \in (0..1) \X (0..1) |-> (0 * v7)][1, 1]) \/ TRUE \/ ({v8 \in DOMAIN ([[v9 \in BOOLEAN |-> TRUE] EXCEPT ![FALSE] = @]) : (Cardinality({v10 \in (0 .. N) : v8}) = [v11 \in (1..65) |-> (v11 % 7)][1])} = {}) \/ (ToString((LET L12 == <<TRUE, 3>> IN [[v13 \in 1..2 |-> 2] EXCEPT ![1] = @, ![2] = @])) = ToString([v14 \in 1..2 |-> 1])) \/ ((CHOOSE v15 \in M : TRUE) = (CHOOSE v16 \in {} : TRUE))) IN (L4 /\ (ENABLED (UNCHANGED x1)))) /\ (x1' \in 0..3))
A2 == ((x1' \in {v17 \in 0..3 : (ENABLED (UNCHANGED x1))}))
A3 == (((IF TRUE THEN BOOLEAN ELSE BOOLEAN) \subseteq BOOLEAN) /\ UNCHANGED x1)
A4 == (\E v18 \in {TRUE, FALSE} : (UNCHANGED x1))
Next == A1 \/ A2 \/ A3 \/ A4
ActProp == [][(FALSE /\ (x1 # 3))]_vars
ActConstr == (x1 >= (IF FALSE THEN x1 ELSE 1))
Spec == Init /\ [][Next]_vars
====
