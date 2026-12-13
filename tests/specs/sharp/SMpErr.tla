---- MODULE SMpErr ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Spec == Init /\ [][Next]_x
ConsInit == x + 1
ActConsNb == IF x = 0 THEN 1 ELSE TRUE
InitPropNb == 1
ActPropNb == [][1]_x
LivePredNb == <>(x + 1)
LiveActNb == []<><<x + x'>>_x
====
