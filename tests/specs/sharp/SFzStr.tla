---- MODULE SFzStr ----
EXTENDS Integers, TLC
VARIABLE x
TypeOK == x \in {"a", "b"}
Init == x = ToString(-2) /\ x \in {"a", "b"}
Next == UNCHANGED x
====
