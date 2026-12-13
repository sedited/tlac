---- MODULE SAssumeTlcGet ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME TLCGet("level") = 0
Init == x = 0
Next == x' = x
====
