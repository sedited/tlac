---- MODULE SLiveTaut ----
EXTENDS Integers
VARIABLES x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
ImpT == <>[]TRUE => TRUE
FalseImp == FALSE => <>(x = 1)
DisjT == <>(x = 1) \/ TRUE
ConjTaut == (<>[]TRUE => TRUE) /\ (FALSE => <>(x = 1))
ConjMix == (<>[]TRUE => TRUE) /\ <>(x = 1)
AlwT == []TRUE
EvAlwT == <>[]TRUE
AlwEvT == []<>TRUE
BoxOrDia == [](x = 0) \/ <>~(x = 0)
EvOrNot == <>(x = 1) \/ ~(<>(x = 1))
WfFalse == WF_x(FALSE)
SfFalse == SF_x(FALSE)
EvXX == <>(x = x)
AlwF == []FALSE
EvF == <>FALSE
====
