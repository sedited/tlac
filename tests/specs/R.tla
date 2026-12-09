---- MODULE R ----
EXTENDS Naturals
CONSTANT Flag
VARIABLE x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == x < 2 /\ x' = x + 1 /\ y' = y
B == y < 1 /\ y' = y + 1 /\ x' = x
Next == A \/ B
Spec == Init /\ [][Next]_vars
F1 == Spec /\ WF_vars(A)
F2 == Spec /\ ((x = 0) => WF_vars(A))
F3 == Spec /\ (WF_vars(A) \/ WF_vars(B))
P1 == []<><<A>>_vars
P2 == <>(x = 2 /\ <>(y = 1))
P3 == [](x = 1 => <>[](y = 1))
P4 == <>(x = 2)
P5 == (x = 1) ~> (y = 1)
P6 == []<>(x = 2)
P7 == <>[](x = 2)
P8 == [](<>(x = 2) /\ <>(y = 1))
====
