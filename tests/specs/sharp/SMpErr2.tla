---- MODULE SMpErr2 ----
EXTENDS Integers, Sequences, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_vars
InvMemInt == x \in 42
NextMemInt == (x \in 42) /\ x' = x /\ y' = y
InvIfEq == (IF x + 1 THEN 0 ELSE 1) = 0
ConsIfEq == (IF x + 1 THEN 0 ELSE 1) = 0
LiveIfEq == <>((IF x + 1 THEN 0 ELSE 1) = 0)
InitBit == x = {1} /\ y = 0
TypeBit == x \in SUBSET {1, 2} /\ y \in 0..1
NextBit == UNCHANGED vars
InvSsoBit == {v \in x : v} = {}
InvIncAnd == (\A u \in 1..3 : y = 0) /\ (x + 1)
InvIncBf == (\A u \in 1..3 : y = 0) /\ (\A v \in {1} : x + v)
InvEnNb == ENABLED (x + 1)
====
