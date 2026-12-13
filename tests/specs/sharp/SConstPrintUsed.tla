---- MODULE SConstPrintUsed ----
EXTENDS Integers, TLC
VARIABLE x
C == Print("cp_used", 1)
Init == x = C
Next == x' = 1 - x
Inv == x = C \/ x = 0
====
