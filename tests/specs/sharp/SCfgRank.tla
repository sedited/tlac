---- MODULE SCfgRank ----
EXTENDS Naturals
CONSTANTS A, B, M1, M2
VARIABLE x
Init == x = CHOOSE s \in {A, "-", "+", "tla_lit"} : TRUE
Next == x' = x
Inv == /\ x = A
       /\ (CHOOSE s \in {B, "-", "tla_lit"} : TRUE) = B
       /\ (CHOOSE m \in {M1, M2} : TRUE) = M1
       /\ 1 + 2 - 1 = 2
====
