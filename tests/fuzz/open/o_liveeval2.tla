---- MODULE o_liveeval2 ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == x' \in {0, 1}
Spec == Init /\ [][Next]_x
Live == [](FALSE => <>((0 % 0) = x))
====
