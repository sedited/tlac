---- MODULE SPrimeMem ----
EXTENDS Naturals
CONSTANT Nil
VARIABLES x, f
TypeX == x \in {0, 1, 2, Nil}
TypeF == f \in [{1, 2} -> {0, 1, 2}]
Init == x = 0 /\ f = [i \in {1, 2} |-> 0]
InitB == x \in {0, 1, 2, 3} /\ TypeX /\ f = [i \in {1, 2} |-> 0]
NextX == x' = x + 1 /\ TypeX' /\ f' = f
NextF == \E i \in {1, 2} : f' = [f EXCEPT ![i] = @ + 1] /\ TypeF' /\ x' = x
Stay == UNCHANGED <<x, f>>
====
