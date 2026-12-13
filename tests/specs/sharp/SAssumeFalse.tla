---- MODULE SAssumeFalse ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME PrintT("pre") /\ FALSE
Init == x = 0
Next == x' = 1 - x
====
