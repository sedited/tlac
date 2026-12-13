---- MODULE SForallInit ----
EXTENDS Integers, Sequences
VARIABLES x, y
Next == UNCHANGED <<x, y>>
InitSingle == \A v \in {1} : (x = v /\ y = 0)
InvSingle == x = 1 /\ y = 0
InitMulti == \A v \in {1, 2} : (x = v /\ y = 0)
InitEmptyErr == \A v \in {} : x = v
InitEmptyOk == (\A v \in {} : x = v) /\ x = 5 /\ y = 0
InvEmptyOk == x = 5 /\ y = 0
InitIn == (\A v \in {1, 2} : x \in {v, 2}) /\ y = 0
InvIn == x = 2 /\ y = 0
InitDisj == \A v \in {1, 2} : (x = v \/ y = v)
InvDisj == (x = 1 /\ y = 2) \/ (x = 2 /\ y = 1)
InitNested == \A u \in {1, 2} : \A v \in {u} : (x = v \/ y = v)
InitExists == (\E S \in {{1}, {1, 2}} : \A v \in S : x = v) /\ (\A v \in {1, 2} : \E w \in {v, 3} : y = w)
InvExists == x = 1 /\ y = 3
InitMultiBound == \A u \in {1}, v \in {2} : (x = u /\ y = v)
InvMultiBound == x = 1 /\ y = 2
InitTuple == \A <<u, v>> \in {<<1, 2>>, <<2, 1>>} : (x = u \/ y = v)
InvTuple == (x = 1 /\ y = 1) \/ (x = 2 /\ y = 2)
InitOrderOk == \A v \in {1, 2, 3} : IF v = 1 THEN x = 1 ELSE IF v = 3 THEN y = x + 1 ELSE y = 2
InvOrderOk == x = 1 /\ y = 2
InitOrderErr == \A v \in {1, 2, 3} : IF v = 1 THEN x = 1 ELSE IF v = 2 THEN y = x + 1 ELSE x = y
InitNonSet == (\A v \in 42 : x = v) /\ y = 0
InitTupBad == (\A <<u, v>> \in {<<1, 2>>, <<3, 4, 5>>} : (x = u /\ FALSE)) /\ y = 0
InitLet == (LET P == x = 1 IN \A v \in {1, 2} : P) /\ (LET c == 1 + 2 + 3 + 4 + 5 IN \A v \in {1} : y = c + v)
InvLet == x = 1 /\ y = 16
InitAgg == (\A v \in {1, 2} : (x \in [{1, 2} -> {1, 2}] /\ x[v] = v)) /\ (\A v \in {1, 2} : (y = [a |-> 1, b |-> 2] /\ y.a <= v))
InvAgg == x[1] = 1 /\ x[2] = 2 /\ y.a = 1 /\ y.b = 2
InitPost == (\A v \in {1} : x = v) /\ x = 2 /\ y = 0
RECURSIVE RecA(_)
RecA(n) == IF n = 0 THEN x = 1 ELSE RecA(n - 1)
RECURSIVE RecB(_)
RecB(n) == IF n = 0 THEN \A v \in {1, 2} : RecA(v) ELSE RecB(n - 1)
InitRec == RecB(2) /\ y = 0
InitLargeLin == \A v \in 1..50000 : (v = 1 => x = 1) /\ (v = 50000 => y = 2)
InvLargeLin == x = 1 /\ y = 2
InitLargeBranch == \A v \in 1..50000 : x \in {0, 1} /\ y = 0
InvLargeBranch == x \in {0, 1} /\ y = 0
InitLargeConflict == \A v \in 1..50000 : (v = 1 => x = 1) /\ (v = 2 => x = 2) /\ y = 0
====
