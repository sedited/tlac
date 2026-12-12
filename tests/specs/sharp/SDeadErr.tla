---- MODULE SDeadErr ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == IF x < 0 THEN (x' = 1) \cdot (x' = 0) ELSE x' = 1 - x
NextBox == [][FALSE /\ x' = x]_<<x>>
Inv == /\ (IF x < 0 THEN \E y : y = x ELSE TRUE)
       /\ (IF x < 0 THEN \A y : y = x ELSE TRUE)
====
