---- MODULE q_sympfx ----
EXTENDS TLC
CONSTANT P
VARIABLES s, t
Init == s = {} /\ t = {}
Next == \E p \in P : \/ s' = s \cup {p} /\ t' = t
                     \/ t' = t \cup {p} /\ s' = s
                     \/ s' = s \ {p} /\ t' = t
Sym == Permutations(P)
====
