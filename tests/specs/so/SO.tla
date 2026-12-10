---- MODULE SO ----
EXTENDS Integers
VARIABLE x
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
Init == x = 0
InitB == x = Sum(-1)
Next == x' = IF x < 2 THEN x + 1 ELSE x
NextB == x' = IF x = 1 THEN Sum(-1) ELSE x + 1
InvA == IF x = 1 THEN Sum(-1) = 0 ELSE TRUE
PropA == [][IF x = 1 THEN Sum(-1) = 0 ELSE TRUE]_x
f[n \in Nat] == f[n]
InvF == IF x = 1 THEN f[0] = 0 ELSE TRUE
====
