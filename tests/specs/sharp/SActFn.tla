---- MODULE SActFn ----
EXTENDS Naturals
VARIABLE x
N[k \in {1, 2}] == x' = ((x + k) % 4) + 1
I[k \in {1, 2}] == x = k
M[a \in {1, 2}, b \in {0}] == x' = ((x + a + b) % 4) + 1
G[a, b \in {1, 2}] == x' = ((x + a * b) % 5) + 1
Init == x = 1
InitF == \E k \in {1, 2} : I[k]
InitA == x \in {1, 2} /\ I[x]
NextN == \E k \in {1, 2} : N[k]
NextM == \E k \in {1, 2} : M[k, 0]
NextG == \E k \in {1, 2} : G[k, 2]
NextD == \E k \in {1, 2, 3} : M[k, 0]
====
