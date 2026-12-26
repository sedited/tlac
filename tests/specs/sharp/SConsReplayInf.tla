---- MODULE SConsReplayInf ----
EXTENDS Naturals

VARIABLES x, y

Init == x = 0 /\ y = {}
Next == (x = 1 /\ x' = 99 /\ y' = Nat) \/ (x < 2 /\ x' = x + 1 /\ y' = {})
Cons == x <= 2
Inv == x # 2

InitShared == x = 0 /\ y = {}
NextShared ==
  /\ y' = ((SUBSET {x + 1}) \cap (SUBSET {1, 2}))
  /\ ((x = 0 /\ x' = 2) \/ (x < 1 /\ x' = x + 1))
ConsShared == x <= 1
TypeShared == x \in 0..2 /\ y \in SUBSET (SUBSET {1, 2})
====
