---- MODULE SOps ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
Ap(F(_), a) == F(a)
Ap2(F(_, _), a, b) == F(a, b)
Dbl(y) == 2 * y
Twice(F(_), a) == F(F(a))
Comp(F(_), G(_), a) == F(G(a))
a ++ b == a + b
RECURSIVE Sum(_), Even(_), Odd(_), Ack(_, _), Cnt(_), SetMax(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
Even(n) == IF n = 0 THEN TRUE ELSE Odd(n - 1)
Odd(n) == IF n = 0 THEN FALSE ELSE Even(n - 1)
Ack(m, n) == IF m = 0 THEN n + 1 ELSE IF n = 0 THEN Ack(m - 1, 1) ELSE Ack(m - 1, Ack(m, n - 1))
MapSeq(s, F(_)) == [i \in DOMAIN s |-> F(s[i])]
Cnt(S) == IF S = {} THEN 0 ELSE LET e == CHOOSE e \in S : TRUE IN 1 + Cnt(S \ {e})
SetMax(S) == IF S = {} THEN 0 ELSE LET e == CHOOSE e \in S : \A f \in S : e >= f IN e
O1 == LET a == 1 + Z b == a + 1 IN b = 2
O2 == LET F(y) == y * 2 IN F(3 + Z) = 6
O3 == Ap(LAMBDA y : y + 1, 2 + Z) = 3
O4 == Ap(Dbl, 2 + Z) = 4
O5 == Ap2(LAMBDA a, b : a - b, 5 + Z, 3) = 2
O6 == Sum(3 + Z) = 6
O7 == LET RECURSIVE G(_) G(n) == IF n = 0 THEN 0 ELSE 2 + G(n - 1) IN G(3 + Z) = 6
O8 == LET g[n \in 0 .. 5] == IF n = 0 THEN 1 ELSE 2 * g[n - 1] IN g[5 + Z] = 32
O9 == Even(4 + Z) /\ ~Even(3 + Z)
O10 == LET a == Z IN LET a2 == a + 1 IN a2 = 1
O11 == Ap(LAMBDA y : LET q == y * y IN q + Z, 3) = 9
O12 == (1 + Z) ++ 2 = 3
O13 == Twice(LAMBDA y : y + 1, Z) = 2
O14 == Comp(Dbl, LAMBDA y : y + 1, 1 + Z) = 4
O15 == LET F(G(_), y) == G(G(y)) IN F(Dbl, 1 + Z) = 4
O16 == MapSeq(<<1 + Z, 2>>, Dbl) = <<2, 4>>
O17 == Ack(2, 2 + Z) = 7
O18 == LET y == x IN y + Z = x
O19 == \A y \in {1, 2} : LET s == y + Z IN s = y
O20 == Cnt({1 + Z, 2, 3}) = 3
O21 == SetMax({3 + Z, 1, 7}) = 7
E_deeprec == Sum(-1 + Z) = 0
E_lamerr == Ap(LAMBDA y : y \div Z, 1) = 0
E_recerr == LET RECURSIVE G(_) G(n) == IF n = 0 THEN 1 \div Z ELSE G(n - 1) IN G(2 + Z) = 0
E_recfcnloop == LET g[n \in Nat] == g[n] IN g[Z] = 0
====
