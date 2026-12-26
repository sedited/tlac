---- MODULE SEnInst ----
EXTENDS Integers
VARIABLE x

M == INSTANCE SEnInstM WITH v <- x + 1
Init == x = 0
NextDisj == M!EnDisj(x) /\ x' = 1
NextConj == M!EnConj(x) /\ x' = 1
====
