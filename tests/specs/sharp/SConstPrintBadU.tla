---- MODULE SConstPrintBadU ----
EXTENDS Integers, TLC
VARIABLE x
BadPrint == IF PrintT("cp_badu") THEN 1 \div 0 ELSE 0
Init == x = 0
Next == x' = 1 - x
====
