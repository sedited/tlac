---- MODULE r_std_override ----
EXTENDS Naturals, Sequences, r_std_mod
VARIABLES s, n
SmallNat == 0..2
LimitedSeq(S) == UNION {[1..k -> S] : k \in 0..1}
TypeOK == s \in Seq({1, 2}) /\ n \in SmallSet
Init == s \in Seq({1, 2}) /\ n \in SmallSet
Next == UNCHANGED <<s, n>>
====
