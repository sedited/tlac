---- MODULE b_lazy ----
EXTENDS Naturals, Sequences
VARIABLE x
f == [i \in 1..2 |-> i]
Op(c, v) == IF c THEN v ELSE 0
Op2(c, v) == Op(c, v) + 0
Ho(F(_), c, v) == IF c THEN F(v) ELSE 0
Inc(n) == n + 1
Init == x = 0
Next == LET G(c, v) == IF c THEN v ELSE 0
            H == f[x + 9]
        IN /\ x < 3
           /\ x' = x + 1 + Op(x > 5, f[x + 3]) + Op2(FALSE, Head(<<>>)) + G(FALSE, f[0]) + Ho(Inc, FALSE, f[7]) + (IF x > 5 THEN H ELSE 0)
Inv == Op(x = 99, Head(<<>>)) = 0
====
