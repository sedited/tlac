---- MODULE LeInitR ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
A1 == [](((<<0>>[x + 1]) = 0) => <>(x = 1))
A2 == []((0 % (x - x) = 1) => <>(x = 1))
A3 == []((Assert(x = 5, "boom")) => <>(x = 1))
A4 == <>(<<1, 1>>[x + 2] = 1)
A5 == (x = 1) ~> (<<2>>[x + 1] = 2)
A6 == [](((<<0>>[x + 2]) = 0) => <>(x = 1))
Inv == x # 1
====
