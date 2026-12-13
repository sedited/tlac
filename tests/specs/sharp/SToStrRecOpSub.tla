---- MODULE SToStrRecOpSub ----
EXTENDS TLC
CONSTANT F(_)
VARIABLE y
Rec == [a |-> y, b |-> 1]
Str == F([a |-> y, b |-> 2])
====
