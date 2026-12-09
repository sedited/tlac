---- MODULE B_Sym ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS P
VARIABLES f, g, m, c

TypeOK ==
  /\ f \in [P -> 0..2]
  /\ g \in [P -> [own : SUBSET P, st : {"a", "b"}]]
  /\ m \subseteq P
  /\ c \in P

Init ==
  /\ f = [p \in P |-> 0]
  /\ g = [p \in P |-> [own |-> {}, st |-> "a"]]
  /\ m = {}
  /\ c \in P

Next ==
  \E p, q \in P :
    \/ /\ f[p] < 2
       /\ Cardinality(g[p].own) < 2
       /\ f' = [f EXCEPT ![p] = @ + 1]
       /\ g' = [g EXCEPT ![p].own = @ \cup {q}]
       /\ m' = m \cup {p}
       /\ c' = q
    \/ /\ g[p].st = "a"
       /\ g' = [g EXCEPT ![p].st = "b"]
       /\ UNCHANGED <<f, m, c>>
    \/ /\ g[p].st = "b"
       /\ f[p] > 0
       /\ g' = [g EXCEPT ![p].st = "a", ![p].own = @ \ {q}]
       /\ m' = m \ {p}
       /\ UNCHANGED <<f, c>>

Sym == Permutations(P)

Inv ==
  /\ Cardinality(m) <= Cardinality(P)
  /\ \A p \in P : Cardinality(g[p].own) <= 2
  /\ (c \in m => f[c] >= 0)
====
