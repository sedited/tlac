---- MODULE SRandSet ----
EXTENDS Integers, FiniteSets, Randomization
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == {x} \in RandomSubsetSet(1, "0.5", {0, 1})
====
