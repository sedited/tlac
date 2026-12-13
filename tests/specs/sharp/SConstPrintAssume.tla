---- MODULE SConstPrintAssume ----
EXTENDS Integers, TLC
VARIABLE x
C == Print("cp_first", 1)
ASSUME Print("cp_second", TRUE)
Init == x = C
Next == x' = 1 - x
====
