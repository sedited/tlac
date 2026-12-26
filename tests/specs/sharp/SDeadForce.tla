---- MODULE SDeadForce ----
EXTENDS Naturals

VARIABLE x

InitEmpty == x = {}
NextNotInNat == (1 \notin Nat /\ x' = Nat \cup {1}) \/ (x' = x)

InitFcn == x = [k \in 1..2 |-> 0]
NextLazyDom == (LET g == [k \in SUBSET (1..(x[1] + 30)) |-> 0] IN g[{}] = 0 /\ x' = g /\ FALSE) \/ (x' = x)
TypeFcn == x \in [1..2 -> 0..1]

InitComp == x = [p \in (1..2) \X (1..2) |-> 0]
NextCompType == (x' = [k \in 1..4 |-> 0] /\ FALSE) \/ (x' = x)
TypeComp == x \in [(1..2) \X (1..2) -> 0..1]

InitSub == x = {1}
NextMunbox == (x' = Nat /\ FALSE) \/ (x' = {"a"} /\ FALSE) \/ (x' = {1, "a"} /\ FALSE) \/ (x' = x)
NextMunboxMixed == x' = {1, "a"}
TypeSub == x \in SUBSET {1, 2}

InitSubEmpty == x = {}
InitSubOne == x = {{}}
NextLDiffErr == x' = ((SUBSET {1}) \ {"a"})
NextLCapOk == x' = ((SUBSET {1}) \cap (SUBSET {1, 2}))
NextLDiffLazyOk == x' = ((SUBSET {1}) \ (SUBSET {1, 2}))
TypeSubSub == x \in SUBSET (SUBSET {1})

InitSubFcn == x = [k \in SUBSET {1} |-> 0]
NextLuLCapDom == LET g == [k \in ((SUBSET {1}) \cap (SUBSET {1, 2})) |-> 0] IN g[{}] = 0 /\ x' = g
NextLuPartFail == LET g == [k \in ((SUBSET {1}) \cap (SUBSET {1, 2})) |-> IF k = {} THEN 0 ELSE 99] IN g[{}] = 0 /\ x' = g
TypeSubFcn == x \in [SUBSET {1} -> 0..1]

InitRecSub == x = [a |-> {}]
NextRecNested == x' = [a |-> ((SUBSET {1}) \cap (SUBSET {1, 2}))]
TypeRecSub == x \in [a : SUBSET (SUBSET {1})]

InitRecFcn == x = [a |-> [k \in SUBSET {1} |-> 0]]
NextRecLzf == LET g == [k \in ((SUBSET {1}) \cap (SUBSET {1, 2})) |-> 0] IN g[{}] = 0 /\ x' = [a |-> g]
TypeRecFcn == x \in [a : [SUBSET {1} -> 0..1]]
====
