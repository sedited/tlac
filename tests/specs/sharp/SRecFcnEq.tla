---- MODULE SRecFcnEq ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE x

InitEq == x = [a |-> 1] \/ x = ("a" :> 1)
NextEq == x' = ("a" :> 1) \/ x' = [a |-> 1]
InvEq ==
  /\ x = [a |-> 1]
  /\ x = ("a" :> 1)
  /\ [a |-> 1] = ("a" :> 1)
  /\ Cardinality({[a |-> 1], ("a" :> 1)}) = 1

InitErr == x = ("a" :> 1)
NextErr == x' = x
InvErr == x.b = 1
====
