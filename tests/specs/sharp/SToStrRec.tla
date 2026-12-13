---- MODULE SToStrRec ----
EXTENDS Naturals, TLC
VARIABLE x
b == 1
INSTANCE SToStrRecSub
Init == x = 0
Next == x' = x
InvMain == ToString([a |-> x, b |-> 2]) = "[a |-> 0, b |-> 2]"
        /\ ToString([b |-> x, a |-> 2]) = "[b |-> 0, a |-> 2]"
        /\ ToString(SubRec) = "[a |-> 0, b |-> 3]"
====
