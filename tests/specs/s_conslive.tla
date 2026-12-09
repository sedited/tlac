---- MODULE s_conslive ----
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 0
A == x' = x + 1 /\ y' = y
B == y < 1 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][A \/ B]_<<x, y>> /\ WF_<<x, y>>(A) /\ WF_<<x, y>>(B)
R == x = 2 /\ x' = 0 /\ y' = y
Spec2 == Init /\ [][A \/ B \/ R]_<<x, y>> /\ WF_<<x, y>>(A)
C == x <= 2
AC == ~(y = 0 /\ y' = 1 /\ x = 2)
L1 == <>(x = 2)
L2 == <>(x = 5)
L3 == <>(y = 1)
====
