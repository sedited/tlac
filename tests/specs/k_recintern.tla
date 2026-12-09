---- MODULE k_recintern ----
EXTENDS Naturals
VARIABLE r
Init == r = [v |-> 0]
Next == r.v < 10000 /\ r' = [v |-> r.v + 1]
====
