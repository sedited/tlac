---- MODULE Rng ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..3 /\ y \in BOOLEAN
Init == x = 0 /\ y = FALSE
Next == x' = x + 1 /\ y' = ~y
====
