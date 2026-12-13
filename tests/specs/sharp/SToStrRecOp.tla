---- MODULE SToStrRecOp ----
EXTENDS Naturals, TLC
VARIABLE x
b == 1
M == INSTANCE SToStrRecOpSub WITH F <- ToString, y <- x
INSTANCE SToStrRecOpSub WITH F <- ToString, y <- x
Init == x = 0
Next == x' = x
InvOp == Str = "[a |-> 0, b |-> 2]"
      /\ M!Str = "[a |-> 0, b |-> 2]"
      /\ ToString(M!Rec) = "[a |-> 0, b |-> 1]"
====
