---- MODULE SAssumeNb ----
EXTENDS Integers
VARIABLE x
ASSUME 42
Init == x = 0
Next == x' = 1 - x
====
