---- MODULE p_prime ----
EXTENDS Naturals
VARIABLE x
Alias == x
Up(v) == v' > v
Inc(v) == v' = v + 1
Gt(v) == v' > v
Init == x = 0
NextParam == (x' \in 0..3 /\ Up(x)) \/ (x < 3 /\ Inc(x))
NextLet == \/ LET y == x IN x < 3 /\ x' = x + 1 /\ y' = y + 1
           \/ x' \in 0..3 /\ LET y == x IN y' > y
NextOp == x' \in 0..3 /\ Gt(x) = TRUE
NextAlias == x < 3 /\ Alias' = Alias + 1
Inv == x <= 3
====
