---- MODULE SAcErr ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x' \in {1, 2} /\ y' \in {1, 2}
AcDiv == x' \div (x - x) = 0
AcEq == x' = "a"
AcFp == <<0, 0>> \notin {<<"a", "a">>}
CDiv == x \div (y - y) = 0
CFp == <<x, 0>> \notin {<<"a", "a">>}
====
