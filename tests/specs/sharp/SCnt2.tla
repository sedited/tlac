---- MODULE SCnt2 ----
EXTENDS Naturals, Integers
VARIABLE x

Init == x = 0
Next ==
  \/ (x = 0 /\ x' \in {1, 2, 3})
  \/ (x = 1 /\ x' = 1)
  \/ (x = 2 /\ x' = 2)
  \/ (x = 3 /\ x' = 4)
  \/ (x = 3 /\ x' = 1)
  \/ (x = 3 /\ x' = 2)
  \/ (x = 3 /\ x' = 5)

Inv == IF x = 4 THEN 1 \div 0 = 0 ELSE TRUE
====
