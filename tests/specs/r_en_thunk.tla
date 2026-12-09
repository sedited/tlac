---- MODULE r_en_thunk ----
EXTENDS Naturals, FiniteSets
VARIABLES x, y
TypeOK == x \in 0..2 /\ y \in 0..2
Step(v) == x < 2 /\ x' = x + 1 /\ y' = v
Check(u) == IF ENABLED Step(u) THEN u ELSE 0
Init == x = 0 /\ y = 0
Next ==
  LET big == {i \in 0..2 : i <= x /\ i + 1 <= 3 /\ (i = 0 \/ i = 1 \/ i = 2)
                           /\ Cardinality({j \in 0..2 : j <= i}) >= 1
                           /\ Cardinality({j \in 0..2 : j >= i}) >= 1}
  IN /\ x < 2
     /\ y' = Check(IF x \in big THEN x + 1 ELSE 0)
     /\ x' = x + 1
====
