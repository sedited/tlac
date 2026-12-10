---- MODULE SAct ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
InitPartial == x = 0
IncX == x < 2 /\ x' = x + 1 /\ UNCHANGED y
IncY == y < 1 /\ y' = y + 1 /\ UNCHANGED <<x>>
Next == IncX \/ IncY
NextU == IncX \/ IncY \/ UNCHANGED vars
NextNested == IncX \/ (y < 1 /\ y' = y + 1 /\ UNCHANGED <<x, <<>>>>)
NextPartial == x' = x + 1
NextDouble == x < 2 /\ x' = x + 1 /\ x' = x + 1 /\ y' = y
NextConflict == x' = 1 /\ x' = 2 /\ y' = y
NextIn == x' \in {x, x + 1} /\ x' < 3 /\ y' = y
NextPrimeRead == x' = x + 1 /\ y' = x' * 2 /\ x < 2
NextPrimeBefore == y' = x' /\ x' = (x + 1) % 3
NextEx == \E v \in {1, 2} : x' = v /\ y' = y
NextGuardPrime == x' > 5 /\ x' = 1 /\ y' = y
NextIfAct == IF x = 0 THEN x' = 1 /\ y' = y ELSE UNCHANGED vars
NextCaseAct == CASE x = 0 -> x' = 1 /\ y' = y [] x = 1 -> x' = 2 /\ y' = y [] OTHER -> UNCHANGED vars
NextLetAct == LET n == x + 1 IN n < 3 /\ x' = n /\ y' = y
NextFcnVar == x' = x + 1 /\ x < 2 /\ y' = [i \in {1} |-> x]
Step(v) == v < 2 /\ x' = v + 1
NextOp == Step(x) /\ y' = y
NextEn == ENABLED IncX /\ IncX
InvEnX == ENABLED IncX \/ x = 2
InvEnNext == ENABLED Next \/ (x = 2 /\ y = 1)
InvEnFalse == ~ENABLED (x' = x /\ FALSE)
InvEnPrimeCmp == ENABLED (x' = x + 1 /\ x' < 3 /\ y' = y) <=> x < 2
InvEnUnch == ENABLED UNCHANGED vars
InvEnNested == ENABLED (\E v \in {1, 2} : x' = v /\ v > x /\ y' = y) <=> x < 2
InvEnBound == ~ENABLED (x' \in {} /\ y' = y)
TypeOK == x \in 0 .. 2 /\ y \in 0 .. 1
ActInc == [][x' >= x]_x
ActIncV == [][x' >= x /\ y' >= y]_vars
ActBad == [][x' = x]_x
ActAngle == [][x' = x + 1 \/ y' = y + 1]_vars
ActUnch == [][UNCHANGED x \/ x' = x + 1]_<<x>>
ActEnab == [][ENABLED IncY \/ y = 1]_vars
ActErr == [][1 \div (x' - x - 1) = 0]_x
ActNb == [][x' + 1]_x
LiveAng == <><<IncX>>_vars
====
