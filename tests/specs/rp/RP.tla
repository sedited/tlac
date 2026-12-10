---- MODULE RP ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' \in {1, 2}
InvD == x = 0 \/ 1 \div (x - x) = 0
InvE == x = 0 \/ <<1>>[x + 1] = 1
InvA == x = 0 \/ Assert(FALSE, "a")
InvM == x = 0 \/ x % 0 = 1
Inv1 == x # 1 \/ 1 \div (x - x) = 0
====
