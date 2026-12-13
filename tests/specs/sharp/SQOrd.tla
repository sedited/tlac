---- MODULE SQOrd ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
InvE == \E a \in {0, 1}, b \in {0, 1} : (a = 1 /\ b = 0) \/ (a = 0 /\ b = 1 /\ 1 \div Z = 0)
InvA == \A a \in {0, 1}, b \in {0, 1} : ~(a = 1 /\ b = 0) /\ ((a = 0 /\ b = 1) => 1 \div Z = 0)
InvG == \E a, b \in {0, 1} : (a = 1 /\ b = 0) \/ (a = 0 /\ b = 1 /\ 1 \div Z = 0)
====
