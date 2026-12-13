---- MODULE SRecMut ----
EXTENDS Integers
VARIABLES x
vars == <<x>>
RECURSIVE A(_), B(_)
A(n) == IF n = 0 THEN x' = 0 ELSE (x' = n \/ B(n - 1))
B(n) == IF n = 0 THEN x' = 5 ELSE A(n - 1)
RECURSIVE C(_)
H(n) == C(n - 1)
C(n) == IF n = 0 THEN x' = 0 ELSE (x' = n \/ H(n))
Init == x = 0
Next == x < 4 /\ A(x + 1)
NextH == x < 4 /\ C(x + 1)
RECURSIVE S(_)
S(n) == IF n = 0 THEN x' = (x + 1) % 3 ELSE S(n - 1)
Spec2 == Init /\ [][S(2)]_vars /\ WF_vars(S(1))
L2 == []<>(x = 2)
====
