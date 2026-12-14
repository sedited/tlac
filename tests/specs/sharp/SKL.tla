---- MODULE SKL ----
EXTENDS Naturals, Integers, Sequences
VARIABLE x

Init == x = 0
Next == x' = x
F == [y \in 1..2 |-> [z \in {1} |-> 1 \div (y - 2 + x)]]

InvA == LET f == F IN f[1][1] < 5 /\ Len(f) = 2
InvB == LET f == F IN Len(f) = 2
InvC == LET f == F IN f[1][1] < 5 /\ f = f
====
