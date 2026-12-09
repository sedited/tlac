---- MODULE r_invlvl ----
EXTENDS Integers, Sequences
VARIABLES cy, q
Room(e) == (IF e = -1 THEN 0 ELSE e) * 3
Buf == Room(cy)
Init == cy = -1 /\ q = <<1, 2, 3>>
Next == cy < 3 /\ cy' = cy + 1 /\ UNCHANGED q
Inv == /\ Len(q) = 3
       /\ Head(q) = 1
       /\ Tail(q) = <<2, 3>>
       /\ Append(q, 4)[4] = 4
       /\ SubSeq(q, 1, 2) = <<1, 2>>
       /\ \A i \in 1..Buf : Len(q) + i < 6
====
