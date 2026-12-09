---- MODULE s_live ----
EXTENDS Naturals
VARIABLE x, y
vars == <<x, y>>
Init == x = 0 /\ y \in {0, 1}
A == x < 2 /\ x' = x + 1 /\ y' = y
B == y' = 1 - y /\ x' = x
Next == A \/ B
Spec == Init /\ [][Next]_vars /\ WF_vars(A)
SSpec == Init /\ [][Next]_vars /\ SF_vars(A) /\ WF_vars(B)
PIf == IF y = 0 THEN <>(x = 2) ELSE []<>(y = 0)
PWf == WF_vars(B)
PSf == SF_vars(A) /\ \A v \in {0, 1} : []<>(y = v)
PEA == <>[][A]_vars
PNest == [](x = 1 => <>(x = 2 /\ <>(y = 1)))
====
