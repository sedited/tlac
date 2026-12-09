---- MODULE k_head ----
EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<1, 2>>
Next == \/ Len(q) < 4 /\ q' = Append(q, (Head(q) + Len(q)) % 5)
        \/ Len(q) > 1 /\ q' = Tail(q)
Inv == Head(q) < 5
====
