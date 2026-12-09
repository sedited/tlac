---- MODULE n_letrec ----
EXTENDS Naturals, FiniteSets
VARIABLE x
W(S, a) == LET RECURSIVE F(_)
               F(T) == IF T = {} THEN 0 ELSE (IF x = 0 THEN 1 ELSE a) + F(T \ {CHOOSE e \in T : TRUE})
           IN F(S)
Init == x = 0
Next == x' = (x + 1) % 3
Ok == W({1, 2}, 6 \div x) <= 6
====
