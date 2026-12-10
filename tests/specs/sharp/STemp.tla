---- MODULE STemp ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == x < 2 /\ x' = x + 1 /\ UNCHANGED y
B == y < 1 /\ y' = 1 - y /\ UNCHANGED x
R == x = 2 /\ x' = 0 /\ UNCHANGED y
Next == A \/ B
NextR == A \/ B \/ R
Spec == Init /\ [][Next]_vars
SpecWF == Spec /\ WF_vars(A) /\ WF_vars(B)
SpecWFA == Spec /\ WF_vars(A)
SpecSF == Init /\ [][NextR]_vars /\ SF_vars(A) /\ WF_vars(R)
SpecRWF == Init /\ [][NextR]_vars /\ WF_vars(NextR)
SpecWFx == Spec /\ WF_x(A)
SpecAng == Spec /\ WF_vars(A \/ B)
EvX == <>(x = 2)
EvY == <>(y = 1)
AlwEv == []<>(x = 0)
EvAlw == <>[](x = 2)
Leads == (x = 0) ~> (x = 2)
LeadsY == (x = 1) ~> (y = 1)
ImpEv == [](x = 1 => <>(x = 2))
Safe == [](x <= 2)
SafeBad == [](x <= 1)
Conj == EvX /\ Safe
Disj == EvX \/ EvY
Neg == ~[](x = 0)
EvAng == <><<A>>_vars
AlwEvAng == []<><<NextR>>_vars
BoxAct == [][A \/ B]_vars
EnLive == []<>(ENABLED A) \/ <>[](x = 2)
WFprop == WF_vars(A)
====
