---- MODULE k_reccache ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x < 4
        /\ x' = x + 1
        /\ y' = (IF x % 2 = 0 THEN [a |-> x, b |-> 10 + x] ELSE [b |-> 20 + x, c |-> x]).b
Inv == y \in {0, 10, 21, 12, 23}
====
