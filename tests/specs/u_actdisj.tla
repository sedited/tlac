---- MODULE u_actdisj ----
EXTENDS Naturals
VARIABLE x
Init == x = 65535
L == TRUE \/ x * x # 2
E == \E v \in {0, 1} : 1 \div (1 - v) = 1
C == 0
Next == L /\ x' = x
NextLet == (LET B == TRUE \/ x * x # 2 IN B) /\ x' = x
NextEx == E /\ x' = x
NextC == (C = 0 \/ x * x # 2) /\ x' = x
====
