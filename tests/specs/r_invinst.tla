---- MODULE r_invinst ----
EXTENDS Integers, Sequences
VARIABLES a, q
I == INSTANCE r_invinner WITH v <- a
Init == a = <<>> /\ q = <<1, 2, 3>>
Next == Len(a) < 5 /\ a' = Append(a, 1) /\ UNCHANGED q
Inv == /\ Len(q) = 3
       /\ Head(q) = 1
       /\ Tail(q) = <<2, 3>>
       /\ Append(q, 4)[4] = 4
       /\ SubSeq(q, 1, 2) = <<1, 2>>
       /\ I!Bad
====
