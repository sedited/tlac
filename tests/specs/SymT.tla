---- MODULE SymT ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS P
VARIABLES f, g, m, c, k
TypeOK == /\ f \in [P -> 0..2]
          /\ g \in [P -> [own : SUBSET P, st : {"a", "b"}]]
          /\ m \subseteq P
          /\ c \in P
          /\ k \in [P \X {1, 2} -> BOOLEAN]
Init == /\ f = [p \in P |-> 0] /\ g = [p \in P |-> [own |-> {}, st |-> "a"]] /\ m = {} /\ c \in P
        /\ k = [x \in P \X {1, 2} |-> FALSE]
Next == \E p, q \in P :
          \/ /\ f[p] < 2 /\ f' = [f EXCEPT ![p] = @ + 1] /\ g' = [g EXCEPT ![p].own = @ \cup {q}]
             /\ m' = m \cup {p} /\ c' = q /\ k' = [k EXCEPT ![<<p, 1>>] = ~@]
          \/ /\ g[p].st = "a" /\ g' = [g EXCEPT ![p].st = "b"] /\ k' = [k EXCEPT ![<<q, 2>>] = TRUE]
             /\ UNCHANGED <<f, m, c>>
Sym == Permutations(P)
Inv == Cardinality(m) <= 3 /\ (c \in m => f[c] >= 0)
====
