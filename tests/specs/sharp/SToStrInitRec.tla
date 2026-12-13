---- MODULE SToStrInitRec ----
EXTENDS Naturals, TLC
VARIABLE r, s
b == 1
Init == r = [a |-> 1, b |-> 2] /\ s = ToString(r)
Next == UNCHANGED <<r, s>>
Inv == s = "[a |-> 1, b |-> 2]"
====
