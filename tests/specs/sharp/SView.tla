---- MODULE SView ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y \in {0, 1}
Next == /\ x < 3
        /\ x' = x + 1
        /\ y' = 1 - y
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
ViewX == x
InvBad == x < 2
ActBad == [][x' <= 1]_vars
Cons == x < 2
LiveOK == <>(x = 3)
LiveBad == <>(x = 4)
====
