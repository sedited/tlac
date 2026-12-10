---- MODULE t_allas ----
EXTENDS Integers
VARIABLE x, y
Init == x = 0 /\ y = 0
InitG == x = 0 /\ y = 0 /\ (x = 0 \/ 1 \div (x - x) = 0)
InitP == x = 0 /\ (x = 0 \/ 1 \div (x - x) = 0) /\ y = 0
Nx == x' = 1 - x /\ y' = y
M1 == x' = 1 - x /\ (x = x \/ 1 \div (x - x) = 0) /\ y' = y
M2 == x' = 1 - x /\ y' = y /\ (x = x \/ 1 \div (x - x) = 0)
M3 == x' = 1 - x /\ y' = y /\ (x = 5 \/ 1 \div (x - x) = 0)
M4 == x' = 1 - x /\ y' = y /\ (\E z \in {1, 2} : z = 1 \/ 1 \div (z - z) = 0)
M5 == x' = 1 - x /\ (x = x \/ 1 \div (x - x) = 0 \/ y' = 7) /\ y' = y
====
