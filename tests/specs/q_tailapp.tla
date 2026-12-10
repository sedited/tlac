---- MODULE q_tailapp ----
EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<1, 2>>
Next == \E x \in 1..3 : q' = Tail(Append(q, x))
Inv == Head(q) \in 1..3
====
