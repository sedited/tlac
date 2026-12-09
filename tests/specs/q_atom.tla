---- MODULE q_atom ----
EXTENDS Naturals
CONSTANTS m1, m2
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
StrOne == ~(1 + x \in {"a"})
StrTwo == ~(1 + x \in {"a", "b"})
BoolIn == ~((IF x = 0 THEN "a" ELSE "b") \in {TRUE})
NotIn == 1 + x \notin {"a", "b"}
MvOk == ~(m1 \in {"a", "b"}) /\ ~(1 + x \in {m1, m2}) /\ ~((IF x = 0 THEN "a" ELSE "b") \in {m1})
====
