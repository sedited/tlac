---- MODULE i_rec ----
EXTENDS Naturals, FiniteSets, TLC
VARIABLE x
Init == x = {("a" :> 1), [a |-> 2], [a |-> 1], [b |-> 1, a |-> 0], [i \in {} |-> 0], [k \in {"b", "a"} |-> 0], ("b" :> 1)}
Next == UNCHANGED x
Inv == /\ [a |-> 1] = ("a" :> 1)
       /\ [a |-> 1, b |-> 2] = [k \in {"a", "b"} |-> IF k = "a" THEN 1 ELSE 2]
       /\ Cardinality({[a |-> 1, b |-> 2], [b |-> 2, a |-> 1]}) = 1
       /\ <<1, 2>> = [i \in 1..2 |-> i]
       /\ Cardinality(x) = 6
Inv2 == x = {}
====
