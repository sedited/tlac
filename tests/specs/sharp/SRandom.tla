---- MODULE SRandom ----
EXTENDS Integers, Sequences, FiniteSets, Randomization
VARIABLE x
Init == x = 0
Next == x' = 1 - x
InvSub == x \in RandomSubset(1, {0, 1})
InvSet == {x} \in RandomSetOfSubsets(2, 1, {0, 1})
InvTest == Len(TestRandomSetOfSubsets(2, 1, {x, 1})) = 5
====
