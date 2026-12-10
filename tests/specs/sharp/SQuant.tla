---- MODULE SQuant ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
NextUnb == \E y : x' = y /\ y \in {0, 1}
NextTup == \E <<a, b>> \in {<<0, 1>>, <<1, 0>>} : x = a /\ x' = b
NextNat == \E n \in Nat : n < 2 /\ x' = n
NextNested == \E a \in {0, 1} : \E b \in {a} : x' = b
Q1 == \A y \in {1 + Z, 2} : y > 0
Q2 == \E y \in {1 + Z, 2} : y = 2
Q3 == \E a \in {1 + Z}, b \in {2, 3} : a + b = 4
Q4 == \A a, b \in {1 + Z, 2} : a + b >= 2
Q5 == \E <<a, b>> \in {1 + Z} \X {2} : a < b
Q6 == ~\E y \in {} : Z = 0
Q7 == \A y \in {} : Z = 1
Q8 == \A r \in [a : {1 + Z, 2}] : r.a > 0
Q9 == \E s \in SUBSET {1 + Z, 2} : Cardinality(s) = 2
Q10 == \A y \in {1 + Z} : \E z \in {y} : z = y
Q11 == \E y \in {1 + Z, 2} : \A z \in {1, 2} : y >= z
Q12 == \A <<a, b>> \in {<<1 + Z, 2>>, <<3, 4>>} : b = a + 1
Q13 == ~\E a \in {1 + Z}, b \in {} : TRUE
Q14 == \E y \in BOOLEAN : y
Q15 == \A y \in BOOLEAN : y \/ ~y
Q16 == \E f \in [{1, 2} -> {Z, 1}] : f[1] = 1 /\ f[2] = 0
Q17 == \A y \in 1 .. 0 + Z : FALSE
Q18 == \E a, b \in {1 + Z, 2} : a # b
E_unbex == \E y : y = 1 + Z
E_unbal == \A y : y = 1 + Z
E_tupmis == \E <<a, b>> \in {1 + Z} : TRUE
E_tupmis2 == \E <<a, b>> \in {<<1 + Z>>} : TRUE
E_exseq == \E s \in Seq({1 + Z}) : TRUE
E_exstr == \E s \in STRING : Z = 0
E_exint == \E y \in Int : y = Z
====
