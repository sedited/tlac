---- MODULE g_assert ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\ x < 3
        /\ x' = x + 1
        /\ IF x = 5 THEN Assert(FALSE, "no") ELSE TRUE
        /\ (x < 2 \/ Assert(x < 2, "boom"))
====
