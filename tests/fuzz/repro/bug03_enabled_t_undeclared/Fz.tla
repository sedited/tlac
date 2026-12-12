---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
CONSTANTS N
VARIABLES x1, x2
vars == <<x1, x2>>
R2[S \in SUBSET (0..2)] == IF S = {} THEN 0 ELSE 1 + R2[S \ {CHOOSE e \in S : TRUE}]
Op3(a4) == TRUE
TypeOK == x1 \in BOOLEAN /\ x2 \in 0..3
Init == (FALSE /\ (x2 \in {}))
A1 == TRUE
Next == A1
Live == [](TRUE => <>(\E <<v31, v32>> \in {<<0, 0>>} : (Op3((IF (<<0, 3>> = <<>>) THEN <<>> ELSE Tail(<<0, 3>>))) /\ (ToString((-(v32 \div 0))) # ToString((x2 + (LET L40(p41) == x2 IN (IF x1 THEN L40(v31) ELSE L40(v32)))))) /\ (([a |-> "", b |-> 1] = [a |-> "c", b |-> 0]) => (LET L42 == (((LET L43(p44) == (IF x1 THEN {"c", "s65"} ELSE {"b", "c"}) IN L43(ToString([<<v45, v46>> \in (0..1) \X {"a", "b"} |-> 3]))) # (IF (ENABLED ((x1' = x1) /\ (x1' \in BOOLEAN) /\ (x2' \in 0..3))) THEN {"s64"} ELSE (IF x1 THEN {"c", "c", "b"} ELSE {"a", "b", "c"}))) \/ TRUE \/ Op3((CHOOSE v47 \in {} : TRUE)) \/ x1 \/ TRUE \/ (LET L48(p49) == (CASE (LET L50 == (ENABLED (x1 /\ UNCHANGED x1 /\ (x2' = (63 - p49)) /\ (x2' \in 0..3))) IN (L50 /\ x1)) -> ("a" # "s1") [] (ENABLED (<<(UNCHANGED x1 /\ (x2' = v32) /\ (x2' \in 0..3))>>_x2)) -> ([v51 \in 1..2 |-> "c"] # [v52 \in 1..2 |-> "a"])) IN (IF (IF (\E v53 \in (0..65) : FALSE) THEN FALSE ELSE (x1 = FALSE)) THEN L48(N) ELSE L48(x2)))) IN (L42 /\ (\A v54 \in (2 .. N) : x1)))))))
Spec == Init /\ [][Next]_vars /\ WF_vars(A1)
====
