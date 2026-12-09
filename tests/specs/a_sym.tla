---- MODULE a_sym ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLES f, y
Init == f \in [P -> 0..1] /\ y = IF \E p \in P : f[p] = 1 THEN CHOOSE p \in P : f[p] = 1 ELSE CHOOSE p \in P : TRUE
Next == \E p \in P : f[p] = 0 /\ f' = [f EXCEPT ![p] = 1] /\ y' = CHOOSE q \in P : f'[q] = 1
Perms == Permutations(P)
====
