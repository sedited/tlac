---- MODULE t_eflush ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Init2 == x \in {0, 10}
TypeOK == x \in 0 .. 20
Inv == x # 1
Act == [][x' # 11]_x
Inv11 == x # 11
Cons == x # 11
NextErr == \E z \in {1, 2 + x} : x' = z /\ (z = 1 \/ 1 \div (z - z) = 0)
NextAssert == \E z \in {1, 2 + x} : x' = z /\ (z = 1 \/ Assert(FALSE, "a"))
NextAct == \E z \in {1, 11} : x' = z
NextOut == \E z \in {1, 30} : x' = z
NextCross == \/ x = 0 /\ x' = 1
             \/ x = 10 /\ x' = 1 \div (x - x)
NextDead == x = 0 /\ x' = 1
NextTwo == \/ x' = 1
           \/ x' = 1 \div (x - x)
NextSplit == \E z \in {1, 2} : x' = z /\ (z = 1 \/ 1 \div (z - z) = 0)
NextOp(z) == x' = z /\ (z = 1 \/ 1 \div (z - z) = 0)
NextSplitOp == \E z \in {1, 2} : NextOp(z)
====
