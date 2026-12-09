---- MODULE e_prime ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ y' = x' + y + 1 /\ y' > x' /\ (x' = 2 => y' = 4)
Inv == y < 7
====
