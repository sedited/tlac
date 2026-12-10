---- MODULE u_livestart ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Inv == x # 0
Live == <>[](CHOOSE v \in {} : TRUE)
LiveMul == []<>(0 # 0 * x)
====
