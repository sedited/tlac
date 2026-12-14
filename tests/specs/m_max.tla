---- MODULE m_max ----
EXTENDS Integers
VARIABLES a, b
Init == a = 0 /\ b = 0
Next == \/ a < 4 /\ a' = a + 1 /\ b' = b
        \/ a > 0 /\ b + a <= 6 /\ a' = a - 1 /\ b' = b + a
Load == 2 * a + b
Neg == 0 - a - b
Arg(n) == a + n
Pair == <<a, b>>
LoadLe == Load <= 14
LoadLt == Load <= 13
NegLe == Neg <= 0
NegLt == Neg <= -1
DivZero == 1 \div (a - 1)
InitDivZero == 1 \div a
====
