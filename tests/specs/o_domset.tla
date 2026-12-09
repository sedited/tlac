---- MODULE o_domset ----
EXTENDS Naturals
VARIABLES x, n
Init == x = [{1, 2} -> {0, 1}] /\ n = 0
Next == n < 2 /\ n' = n + 1 /\ x' = x
====
