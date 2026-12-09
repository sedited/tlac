---- MODULE s_recfn ----
EXTENDS Naturals, FiniteSets
VARIABLE x
fact[n \in Nat] == IF n = 0 THEN 1 ELSE n * fact[n - 1]
k[n \in Nat] == IF n = 0 THEN x ELSE k[n - 1] + 1
g[a, b \in 0..3] == IF a = 0 THEN b ELSE g[a - 1, b] + 1
Sum(S) == LET s[T \in SUBSET S] == IF T = {} THEN 0 ELSE LET e == CHOOSE e \in T : TRUE IN e + s[T \ {e}] IN s[S]
Init == x = 0
Next == x < 4 /\ x' = (x + fact[x]) % 5
Inv == fact[x] >= 1 /\ Sum(0..x) = (x * (x + 1)) \div 2 /\ g[x % 4, 3 - (x % 4)] = (x % 4) + 3 - (x % 4) /\ k[2] = x + 2
Bad == x < 2 \/ fact[x - 5] > 0
====
