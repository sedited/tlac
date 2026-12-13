---- MODULE SConstPrintBadUsed ----
EXTENDS Integers, TLC
VARIABLE x
BadPrint == IF PrintT("cp_badused") THEN 1 \div 0 ELSE 0
Init == x = BadPrint
Next == x' = x
====
