---- MODULE SEdgeOps ----
EXTENDS Naturals, TLC

CONSTANT m1, t_1, u_1
VARIABLE x

InitZero == x = 0
NextSame == x' = x
TypeInt == x \in 0..2

InvTvInIntv == x \in 1..(1 \div x)
InvTvInSet == x \in (IF 1 \div x = 0 THEN {1} ELSE {2})

InitLIntvStr == x = ("a" \in 0..300000000)
InitLIntvMv == x = (m1 \in 0..300000000)
InitLIntvTmv == x = (t_1 \in 0..300000000)
InitLSubsetMv == x = (m1 \in SUBSET {1})
InitSmallAtomTmv == x = (t_1 \in {u_1})
InitSmallAtomTmvStr == x = (t_1 \in {"a", "b"})

NextSetInterNatDead == (x' = (Nat \cap 42) /\ FALSE) \/ (x' = x)
InitSetDiffEmpty == x = <<{} \ 42, {} \cap 42, 42 \cap {}>>

InitDoubleSoa == x = {a + b : a, b \in Print("DB_SOA", {1, 2})}
InitDoubleSso == x = {a \in Print("DB_SSO", {1, 2}) : a > 0}
InitDoubleFc == x = [a \in Print("DB_FC", {1, 2}) |-> a]
====
