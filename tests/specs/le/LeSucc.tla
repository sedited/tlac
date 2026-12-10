---- MODULE LeSucc ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Bad == <<0, 0>>[IF x = 2 THEN 3 ELSE 1]
L1 == []((Bad = 0) => <>(x = 3))
L2 == []<>(Bad = 0)
L3 == <>[](Bad = 0)
L4 == []<><<x' = Bad>>_x
L5 == []((x % (2 - x) = 0) => <>(x = 3))
L6 == []<>(Assert(x # 2, "boom"))
Inv == x < 2
====
