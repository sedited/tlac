---- MODULE SAssumeErr ----
EXTENDS Integers
VARIABLE x
ASSUME 1 \div 0 = 0
Init == x = 0
Next == x' = 1 - x
====
