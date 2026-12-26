---- MODULE SConsOot ----
EXTENDS Integers
VARIABLE f, x

TypeAgg == f \in [1..2 -> 0..2] /\ x = 0
InitAgg == f = [i \in 1..2 |-> 0] /\ x = 0
NextAgg == f' = [f EXCEPT ![1] = @ + 1] /\ x' = 0
ConsAgg == f[1] <= 2

TypeEnum == x \in {"a", "b"} /\ f = 0
InitEnum == x = "a" /\ f = 0
NextEnum == x' = 42 /\ f' = 0
ConsEnum == x \in {"a", "b"}
AConsEnum == x' = 99

TypeInt == x \in 0..2 /\ f = 0
InitInt == x = 0 /\ f = 0
NextInt == x' = -1 /\ f' = 0
ConsInt == x >= 0
====
