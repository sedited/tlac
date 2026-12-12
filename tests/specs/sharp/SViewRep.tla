---- MODULE SViewRep ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
InitBoth == x = 0 /\ y \in {1, 0}
A == x < 3 /\ x' = x + 1 /\ y' = y
B == x < 3 /\ x' = x + 1 /\ y' = 1 - y
NextAB == A \/ B
NextBA == B \/ A
NextEx == x < 3 /\ x' = x + 1 /\ \E d \in {1, 0} : y' = (y + d) % 2
NextW == \/ x < 3 /\ x' = x + 1 /\ y' = 1 - y
         \/ x = 3 /\ y = 1 /\ x' = 0 /\ y' = y
ViewX == x
ViewPair == <<x % 2>>
Inv == ~(x = 3 /\ y = 1)
InvY == y = 0
====
