---- MODULE r_sym_union ----
EXTENDS Naturals, TLC
CONSTANTS A, B
VARIABLES f, g
TypeOK == f \in [A -> 0..1] /\ g \in [B -> 0..1]
Init == f = [a \in A |-> 0] /\ g = [b \in B |-> 0]
Next == \/ \E a \in A : f[a] = 0 /\ f' = [f EXCEPT ![a] = 1] /\ UNCHANGED g
        \/ \E b \in B : g[b] = 0 /\ g' = [g EXCEPT ![b] = 1] /\ UNCHANGED f
Sym == Permutations(A) \cup Permutations(B)
====
