---- MODULE SSymLazy ----
EXTENDS TLC, Integers
CONSTANT a, b
VARIABLES x, y

Sym == Permutations({a, b})

InitSub == x = a /\ y = SUBSET {x}
NextSub == x' = b /\ UNCHANGED y
InvSub == {x} \in y

InitFcn == x = a /\ y = [{x} -> 1..2]
NextFcn == x' = b /\ UNCHANGED y
InvFcn == [k \in {x} |-> 1] \in y

InitCup == x = a /\ y = (SUBSET {x} \cup {{x}})
NextCup == x' = b /\ UNCHANGED y
InvCup == {x} \in y
====
