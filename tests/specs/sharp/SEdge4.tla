---- MODULE SEdge4 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x, y
vars == <<x, y>>

Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_vars

\* 1. ENABLED inside set-filter membership (no duplicate _se param)
NextEnDup == x' \in {v \in {0, 1} : ENABLED (x' \in {0, 1} /\ y' = y)} /\ y' = y

\* 2-4. FcnLambdaValue.toFcnRcd() error in Next / ActProp exits 75 (FingerprintException)
NextLzDiv0 == (LET f == [u \in {1, 2} |-> 1 \div (u - 2 + (x - x))] IN DOMAIN f = {1, 2}) /\ x' = x /\ y' = y
NextLzConst == (LET f == [u \in {1, 2} |-> 1 \div (u - 2)] IN DOMAIN f = {1, 2}) /\ x' = x /\ y' = y
ActDom == [][(LET f == [u \in {1, 2} |-> 1 \div (u - 2 + (x - x))] IN DOMAIN f = {1, 2}) \/ x' = x]_vars

\* 5. LET lazy-function domain cache after bounded \A in Init (runtime allAssigned)
InitLzFa == (\A v \in {0, 1} : (v = 0 => x = 0)) /\ y = 0 /\ (LET f == [u \in {1, 2} |-> 1 \div (u - 2)] IN f[1] = -1 /\ DOMAIN f = {1, 2})

\* 6. Infinite-domain lazy function in LET inside Next (no eager bv(m) materialization)
NextLzInf == (LET f == [u \in Nat |-> 1 \div (u - 2)] IN 0 \in DOMAIN f) /\ x' = 1 - x /\ y' = y

\* 7-8. Short-circuiting disjunction in Init once all vars assigned (static & after \A)
InitDisjSc == x = 0 /\ y = 0 /\ (TRUE \/ (Any # Any))
InitDisjFa == (\A v \in {0, 1} : (v = 0 => x = 0)) /\ y = 0 /\ (TRUE \/ <<TRUE>>[2])

\* 9. Constant-level PrintT invariant
InvConstPrint == PrintT(<<"P", "e4">>)

\* 10. Direct application of tuple-pattern function constructor evaluates lazily
NextTupLazy == x' = [<<u, v>> \in (0..1) \X (0..1) |-> x \div u][1, 0] /\ y' = 1 - y

\* 11. Liveness state predicate with lazy-function LET falls back to TLC decomposition
LiveLz == <>(LET f == [u \in {1, 2} |-> 1 \div (u - 2 + (x - x))] IN f[1] = -1 /\ DOMAIN f = {1, 2})

\* 12. State CONSTRAINT error during Next prints no trace
ConsErr == IF x = 1 THEN PrintT({0, "a"}) ELSE TRUE

\* 13. Incomplete successor on typed variable prints null cleanly and exits 75
InitSub == x = {} /\ y = 0
TypeSub == x \in SUBSET {"a", "b"} /\ y \in 0..1
NextIncomp == [(x' = {"a"} /\ UNCHANGED y)]_y

\* 14. Invariant error replay preserves exact TLC distinct state count
NextBig == x' \in 0..15 /\ y' \in 0..2
InvErrBig == IF x = 15 THEN PrintT({0, "a"}) ELSE TRUE

\* 15. Invariant violation under liveness (BATCH=0) truncates trace like TLC when action later errors
NextTrunc == (TRUE \/ (CHOOSE v \in {} : TRUE)) /\ x' = 1 - x /\ y' = y
SpecTrunc == Init /\ [][NextTrunc]_vars
InvZero == x = 0
LiveTriv == FALSE ~> (x = 1)
====
