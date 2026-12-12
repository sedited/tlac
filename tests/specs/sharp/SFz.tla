---- MODULE SFz ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Partial == x' = 1 \/ y' = 1
LazyDom == x < 2 /\ x' = x + 1 /\ y' = y /\ 0 \in DOMAIN [v \in Nat |-> 0]
Any2 == x' \in {1, 2} /\ y' \in {1, 2}
AcErr == <<0, 0>> \notin {<<"a", "a">>}
RECURSIVE RA(_)
RA(n) == IF n <= 0 THEN FALSE ELSE (ENABLED ((IF TRUE THEN FALSE ELSE FALSE) /\ x' = x) /\ x' = x /\ y' = y) \/ RA(n - 1)
EnRec == RA(1)
InitEx == \E q1 \in {1, 2}, q2 \in {1, 2} : x = q1 /\ y = q2
NextEx == \E q1 \in {1, 2}, q2 \in {1, 2} : x' = q1 /\ y' = q2
InvY == y # 2
InvX == x # 2
====
