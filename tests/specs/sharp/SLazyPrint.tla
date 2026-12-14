---- MODULE SLazyPrint ----
EXTENDS Naturals, Integers, TLC
VARIABLE x

Init == x = 0
Next == x' = x

InvFin == [i \in 1..3 |-> PrintT(<<"c", i, x>>)][2]
InvInfExc == LET g == [[n \in Nat |-> n + x] EXCEPT ![1] = Print("p", 9)] IN g[1] = 9 /\ g[2] = 2 /\ g[1] = 9
====
