---- MODULE SE2Fuzz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
VARIABLES x1, x2, x3
vars == <<x1, x2, x3>>

InitEn == x1 = 0 /\ x2 = 0 /\ x3 = 0
NextEn == UNCHANGED vars
InvEn == {} \in {v \in {} : ENABLED FALSE}

TypeSub == x1 \in [0..1 -> SUBSET {0, 1, 3}] /\ x2 = 0 /\ x3 = 0
InitSub == x1 \in [0..1 -> SUBSET {0, 1, 3}] /\ x2 = 0 /\ x3 = 0
NextSub == UNCHANGED vars

InitSubOot == x1 = [i \in 0..1 |-> {0}] /\ x2 = 0 /\ x3 = 0
NextSubOot == x1' = [i \in 0..1 |-> {2}] /\ UNCHANGED <<x2, x3>>

TypeInc == x1 \in BOOLEAN /\ x2 \in 0..1 /\ x3 = 0
InitInc == x1 = FALSE /\ x2 \in 0..1 /\ x3 = 0
IncAct == x1' \in BOOLEAN /\ x3' = 0
NextInc == IncAct

TypeAgg == x1 \in [a : {"a", "b"}, b : {"a", "b"}] /\ x2 \in BOOLEAN /\ x3 \in BOOLEAN
InitAgg == x1 = [a |-> "a", b |-> "a"] /\ x2 = FALSE /\ x3 = FALSE
AggAct1 == x2' = x2
AggAct2 == UNCHANGED vars
NextAgg == AggAct1 \/ AggAct2

InitRec == x1 = 0 /\ x2 = 0 /\ x3 = 0
RECURSIVE RecAct(_)
RecAct(n) == IF n <= 0 THEN [x1' = 1 /\ x2' = 0 /\ x3' = 0]_x1 ELSE RecAct(n - 1)
RecOther == UNCHANGED vars
NextRec == RecOther \/ RecAct(1)

TypeBatch == x1 \in {1, 2, 3} /\ x2 \in [(0..1) \X {"a", "b"} -> BOOLEAN] /\ x3 \in {0, 65535, 65536}
InitBatch == x1 \in {1, 2, 3} /\ x2 = <<>> /\ x3 = 0
NextBatch == x1' \in {1, 2, 3} /\ x2' \in [(0..1) \X {"a", "b"} -> BOOLEAN] /\ x3' \in {0, 65535, 65536}
InvBatch == (x3 > 0) => (CHOOSE v \in {} : TRUE) = 0

InitSa == x1 \in {0, 1} /\ x2 = 0 /\ x3 = 0
NextSa == [x1' \in 0..2 /\ x2' \in 0..1 /\ x3' = 0]_x2
ActPropFalse == [][FALSE]_vars

TypeAe == x1 \in 0..1 /\ x2 \in 0..1 /\ x3 = 0
InitAe == x1 = 0 /\ x2 = 0 /\ x3 = 0
Ae1 == x1' \in 0..1 /\ x2' \in 0..1 /\ x3' = 0
Ae2 == x1' \in {v \in 0..1 : CHOOSE w \in {} : TRUE} /\ UNCHANGED <<x2, x3>>
NextAe == (Ae1 \/ Ae2) /\ TypeAe'
ActPropMod0 == [][(1 % 0) = 0]_vars

InitAny == x1 = 0 /\ x2 = 0 /\ x3 = 0
NextAny == ({Any} = {Any}) /\ UNCHANGED vars

TypeDiv0 == x1 \in [{"a", "b"} -> SUBSET (0..1)] /\ x2 = 0 /\ x3 = 0
InitDiv0 == x1 = [v \in {"a", "b"} |-> {}] /\ x2 = 0 /\ x3 = 0
NextDiv0 == x1' = [v \in {"a", "b"} |-> {2 \div 0}] /\ UNCHANGED <<x2, x3>>
====
