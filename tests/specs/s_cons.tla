---- MODULE s_cons ----
EXTENDS Naturals
VARIABLE x, y
Init == x \in {0, 1, 5} /\ y = 0
Next == \/ x' = x + 1 /\ y' = y
        \/ y' = y + 1 /\ x' = x
Constraint == x + y <= 3
ActCon == ~(x' = 3 /\ y = 0)
Inv == x + y <= 6
Inv2 == x + y # 4
Inv3 == x # 5
Prop == [][x' >= x]_<<x, y>>
Prop2 == [][x' # 4]_<<x, y>>
====
