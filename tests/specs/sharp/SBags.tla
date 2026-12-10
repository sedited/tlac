---- MODULE SBags ----
EXTENDS Integers, Bags
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == BagToSet(SetToBag({x})) = {x}
====
