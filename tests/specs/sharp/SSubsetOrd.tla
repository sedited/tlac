---- MODULE SSubsetOrd ----
EXTENDS Naturals
VARIABLES f, g
TypeOK == f \in [{1, 2} -> SUBSET {"a", "b", "c"}] /\ g \in [{1, 2} -> SUBSET {1, 2, 3, 4}]
Inv == \A i \in {1, 2} : f[i] # {"c"} /\ f[i] # {"a", "b"}
InvG == g[2] # {1, 4} /\ g[2] # {2, 3}
Init == f \in [{1, 2} -> SUBSET {"a", "b", "c"}] /\ g = [i \in {1, 2} |-> {}]
InitG == f = [i \in {1, 2} |-> {}] /\ g \in [{1, 2} -> SUBSET {1, 2, 3, 4}]
Next == UNCHANGED <<f, g>>
====
