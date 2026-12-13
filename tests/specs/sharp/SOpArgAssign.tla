---- MODULE SOpArgAssign ----
EXTENDS Integers
VARIABLES x, y
Op(R(_, _), v) == R(x, v)
Step(R(_, _), v) == R(x', v)
Comb(F(_, _), a, b) == F(a, b)
Apply1(P(_)) == P(<<x, y>>)
InnerI(Q(_, _), v) == Q(x, v)
OuterI(R(_, _), v) == InnerI(R, v)
InnerN(Q(_, _), v) == Q(x', v)
OuterN(R(_, _), v) == InnerN(R, v)
MyEq(a, b) == a = b

InitEq == Op(=, 1) /\ y = 0
InvEq == x = 1 /\ y = 0
InitIn == Op(\in, {1, 2}) /\ y = 0
InvIn == x \in {1, 2} /\ y = 0
InitZero == x = 0 /\ y = 0
NextUnch == UNCHANGED <<x, y>>
NextEq == x < 2 /\ Step(=, x + 1) /\ UNCHANGED y
InvNextEq == x \in 0..2 /\ y = 0
NextIn == Step(\in, {1, 2}) /\ UNCHANGED y
InvNextIn == x \in {0, 1, 2} /\ y = 0
InitAndOr == Comb(/\, Comb(\/, x = 1, x = 2), y = 3)
InvAndOr == x \in {1, 2} /\ y = 3
NextAndOr == Comb(/\, Comb(\/, x' = 1, x' = 2), y' = 3)
InvNextAndOr == (x = 0 /\ y = 0) \/ (x \in {1, 2} /\ y = 3)
InitImp == Comb(=>, TRUE, x = 1) /\ y = 0
NextImp == (x = 1 /\ Comb(=>, x = 1, x' = 2) /\ UNCHANGED y) \/ (x = 2 /\ UNCHANGED <<x, y>>)
InvImp == x \in {1, 2} /\ y = 0
NextUnchArg == Apply1(UNCHANGED)
InitNested == OuterI(\in, {0, 1}) /\ y = 0
NextNested == x < 2 /\ OuterN(=, x + 1) /\ UNCHANGED y
InvNested == x \in 0..2 /\ y = 0
InitForall == (\A v \in {1} : Op(=, v)) /\ (\A v \in {1, 2} : Comb(\in, y, {v, 2}))
InvForall == x = 1 /\ y = 2
InitUserLet == Op(MyEq, 0) /\ (LET F(a, b) == a = b IN Comb(F, y, 0))
NextLam == x = 0 /\ Step(LAMBDA a, b : a = b, 1) /\ UNCHANGED y
InvUserLam == x \in {0, 1} /\ y = 0
====
