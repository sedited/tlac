---- MODULE SToStrRecSub ----
EXTENDS TLC
VARIABLE x
InvSub == ToString([a |-> x, b |-> 1]) = "[a |-> 0, b |-> 1]"
SubRec == [a |-> x, b |-> 3]
====
