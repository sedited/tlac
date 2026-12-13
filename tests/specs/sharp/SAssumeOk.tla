---- MODULE SAssumeOk ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME 1 + 1 = 2
ASSUME PrintT(1..3)
Init == x = 0
Next == x' = 1 - x
====
