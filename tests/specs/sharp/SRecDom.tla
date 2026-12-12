---- MODULE SRecDom ----
EXTENDS Naturals
VARIABLE x
F[i \in 1..4] == IF i = 1 THEN 1 ELSE F[i - 1] + i
G[i \in 0..2, j \in 0..2] == IF i = 0 THEN j ELSE G[i - 1, j] + 1
N[k \in {1, 2}] == x' = ((x + k) % 4) + 1
THEOREM T1 == x \in 1..4
THEOREM T2 == x' \in 1..4
Init == T1 /\ ENABLED T2
Next == \E k \in {1, 2} : N[k]
Inv ==
  /\ DOMAIN F = 1..4
  /\ DOMAIN G = (0..2) \X (0..2)
  /\ \E i \in DOMAIN F : F[i] = 10
  /\ G[2, 2] = 4
====
