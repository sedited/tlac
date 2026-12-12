---- MODULE SRecFnIn ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
f[i \in 0..3] == [j \in 0..2 |-> IF i = 0 THEN j + x ELSE f[i - 1][j] + 1]
g[i \in 0..3] == [j \in 0..2 |-> IF j = 0 THEN i ELSE g[i][j - 1] + 1]
InvF == f[3][2] = 5 + x
InvG == g[2][2] = 4
====
