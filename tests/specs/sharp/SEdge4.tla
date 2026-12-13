---- MODULE SEdge4 ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x, y
vars == <<x, y>>

Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = y
Spec == Init /\ [][Next]_vars

NextEnDup == (x \in {v \in {0, 1} : ENABLED (x' = v /\ y' = y)}) /\ x' = 1 - x /\ y' = y

NextLzDiv0 == (LET f == [u \in {1, 2} |-> 1 \div (u - 2 + (x - x))] IN DOMAIN f = {1, 2}) /\ x' = x /\ y' = y
NextLzConst == (LET f == [u \in {1, 2} |-> 1 \div (u - 2)] IN DOMAIN f = {1, 2}) /\ x' = x /\ y' = y
ActDom == [][(LET f == [u \in {1, 2} |-> 1 \div (u - 2 + (x - x))] IN DOMAIN f = {1, 2}) \/ x' = x]_vars

InitLzFa == (\A v \in {0, 1} : (v = 0 => x = 0)) /\ y = 0 /\ (LET f == [u \in {1, 2} |-> 1 \div (u - 2)] IN f[1] = -1 /\ DOMAIN f = {1, 2})

NextLzInf == (LET f == [u \in Nat |-> 1 \div (u - 2)] IN 0 \in DOMAIN f) /\ x' = 1 - x /\ y' = y

InitDisjSc == \A v \in {0, 1} : IF v = 0 THEN (x = 0 /\ y = 0) ELSE (TRUE \/ <<TRUE>>[2])
InitDisjFa == (\A v \in {0, 1} : (v = 0 => x = 0)) /\ y = 0 /\ (TRUE \/ <<TRUE>>[2])

InvConstPrint == PrintT(<<"P", "e4">>)

NextTupLazy == x' = [<<u, v>> \in (0..1) \X (0..1) |-> x \div u][1, 0] /\ y' = 1 - y

LiveLz == <>(LET f == [u \in {1, 2} |-> 1 \div (u - 2 + (x - x))] IN f[1] = -1 /\ DOMAIN f = {1, 2})

ConsErr == IF x = 1 THEN PrintT({0, "a"}) ELSE TRUE

InitSub == x = {} /\ y = 0
TypeSub == x \in SUBSET {"a", "b"} /\ y \in 0..1
NextIncomp == [(x' = {"a"} /\ UNCHANGED y)]_y

NextBig == x' \in 0..25 /\ y' \in 0..2
InvErrBig == IF x = 25 THEN PrintT({0, "a"}) ELSE TRUE

NextTrunc == (TRUE \/ (CHOOSE v \in {} : TRUE)) /\ x' = 1 - x /\ y' = y
SpecTrunc == Init /\ [][NextTrunc]_vars
InvZero == x = 0
LiveTriv == FALSE ~> (x = 1)

Apply1(g) == g[1]
NextFcnSubDiv0 == ([u \in SUBSET {1} |-> 1 \div (x - x)] = [u \in SUBSET {1} |-> 0]) /\ x' = x /\ y' = y
NextFcnSubAssert == ([u \in SUBSET {1} |-> Assert(x = 1, "m")] = [u \in SUBSET {1} |-> TRUE]) /\ x' = x /\ y' = y
NextFcnIfAppDiv0 == x' = (IF x = 0 THEN [u \in {1, 2} |-> 1 \div (x - x)] ELSE [u \in {1, 2} |-> 0])[1] /\ y' = y
NextFcnOpAppAssert == x' = Apply1([u \in {1, 2} |-> Assert(x = 1, "m")]) /\ y' = y

NextTupNonTup1 == x' = [<<u, v>> \in {1, 2} |-> (x - x) + u][1] /\ y' = y
NextTupMulti1 == x' = [u \in {1}, v \in {2} |-> (x - x) + u + v][1] /\ y' = y
NextTupProd1 == x' = [<<u, v>> \in (0..1) \X (0..1) |-> (x - x) + u + v][1] /\ y' = y

ConsNextAssert == x = 0 \/ Assert(FALSE, "m")
ConsNextDiv0 == x = 0 \/ (1 \div 0) = 0
AConsAssert == Assert(FALSE, "m")
AConsDiv0 == (1 \div 0) = 0
====
