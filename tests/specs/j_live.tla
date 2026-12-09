---- MODULE j_live ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Next2 == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Spec2 == Init /\ [][Next2]_x /\ WF_x(Next2)
Live == <>(x = 1)
Live2 == <>(x = 2)
====
