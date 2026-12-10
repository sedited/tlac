---- MODULE SCfg ----
EXTENDS Integers, FiniteSets, TLC
CONSTANTS N, Procs, P1, P2, Def, OpC(_)
VARIABLES x, owner
vars == <<x, owner>>
Init == x = 0 /\ owner = P1
Next == \/ x < N /\ x' = x + 1 /\ UNCHANGED owner
        \/ \E p \in Procs : owner' = p /\ UNCHANGED x
Init2 == x \in 0 .. 1 /\ owner \in Procs
Spec == Init /\ [][Next]_vars
TypeOK == x \in 0 .. N /\ owner \in Procs
Inv1 == x < N
Inv2 == owner = P1 \/ x > 0
Bound == x < 2
ActBound == x' # 2
ActC == owner' = owner \/ x = 0
Prop == [][x' >= x]_x
LiveP == <>(x = N)
Lim == 2
Lim2 == Lim + 1
MyN == 3
Sym == Permutations(Procs)
InvDef == Def + 0 = 7
InvOp == OpC(2) = 4
Dbl(a) == a * 2
View == x
ASSUME N > 0
====
