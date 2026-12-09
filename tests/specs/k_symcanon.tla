---- MODULE k_symcanon ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE f
Init == f \in [P -> 0..3]
Next == \E p \in P : f[p] < 3 /\ f' = [f EXCEPT ![p] = f[p] + 1]
Perms == Permutations(P)
====
