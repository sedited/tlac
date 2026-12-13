---- MODULE SConstPrintUnused ----
EXTENDS Integers, TLC
VARIABLE x
Unused == Print("cp_unused", 2)
Init == x = 0
Next == x' = 1 - x
====
