---- MODULE SArith ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
D1 == (7 + Z) \div 2 = 3
D2 == (-7 + Z) \div 2 = -4
D3 == (7 + Z) \div (-2) = -4
D4 == (-7 + Z) \div (-2) = 3
D5 == (-1 + Z) \div 3 = -1
D6 == (0 + Z) \div 5 = 0
D7 == (-2147483647 - 1 + Z) \div 2 = -1073741824
M1 == (-7 + Z) % 2 = 1
M2 == (7 + Z) % 3 = 1
M3 == (-6 + Z) % 3 = 0
M4 == (-2147483647 - 1 + Z) % 7 = 5
M5 == (5 + Z) % 1 = 0
P1 == (2 + Z) ^ 10 = 1024
P2 == (2 + Z) ^ 0 = 1
P3 == (0 + Z) ^ 0 = 1
P4 == (-2 + Z) ^ 3 = -8
P5 == (2 + Z) ^ 30 = 1073741824
P6 == (-2 + Z) ^ 31 = -2147483647 - 1
N1 == -(3 + Z) = -3
N2 == 2147483647 + Z = 2147483647
N3 == -2147483647 - 1 + Z < -2147483647
N4 == (65535 + Z) * 32768 = 2147450880
N5 == (-65536 + Z) * 32768 = -2147483647 - 1
N6 == (46340 + Z) * 46340 = 2147395600
N7 == 2147483646 + 1 + Z = 2147483647
C1 == (1 + Z) < 2 /\ (2 + Z) > 1 /\ (2 + Z) \leq 2 /\ (2 + Z) =< 2 /\ (2 + Z) <= 2 /\ (2 + Z) \geq 2 /\ (2 + Z) >= 2
C2 == ~((2 + Z) < 2) /\ ~((1 + Z) > 1) /\ (-1 + Z) < 0
I1 == (5 + Z) .. 4 = {}
I2 == (1 + Z) .. 3 = {1, 2, 3}
I3 == (3 + Z) .. 3 = {3}
I4 == (-2 + Z) .. 0 = {-2, -1, 0}
I5 == 2147483646 + Z .. 2147483647 = {2147483646, 2147483647}
I6 == (2147483647 + Z) \in (0 + Z) .. 2147483647
S1 == 0 + Z \in Nat /\ -1 + Z \notin Nat /\ -1 + Z \in Int /\ 2147483647 + Z \in Nat
S2 == (1 + Z) .. 3 \subseteq Nat /\ {-1 + Z} \subseteq Int /\ ~({-1 + Z} \subseteq Nat)
S3 == \A n \in 0 .. (3 + Z) : n \in Nat
S4 == (1 + Z) .. 3 \in SUBSET Nat
E_div0 == (7 + Z) \div Z = 0
E_mod0 == (7 + Z) % Z = 0
E_modneg == (7 + Z) % (-2 + Z) = 1
E_addof == 2147483647 + 1 + Z = 0
E_subof == -2147483647 - 2 + Z = 0
E_mulof == (65536 + Z) * 65536 = 0
E_mulnegof == (-65536 + Z) * 32769 = 0
E_powof == (2 + Z) ^ 31 = 0
E_powneg == (2 + Z) ^ (-1 + Z) = 0
E_pow00neg == (0 + Z) ^ (-1 + Z) = 0
E_negmin == -(-2147483647 - 1 + Z) = 0
E_divminneg == (-2147483647 - 1 + Z) \div (-1 + Z) = 0
E_ltstr == (1 + Z) < "a"
E_ltstr2 == "a" < "b"
E_ltbool == TRUE < 1 + Z
E_addstr == (1 + Z) + "a" = 0
E_addbool == TRUE + (1 + Z) = 0
E_addset == {1} + (1 + Z) = 0
E_negstr == -"a" = 0
E_rngstr == (1 + Z) .. "a" = {}
E_natstr == "a" \in Nat
E_intstr == {Z} \in Int
E_enumnat == \E n \in Nat : n = 1 + Z
E_allnat == \A n \in Nat : n >= Z
E_cardint == Cardinality(Int) = Z
E_cardbig == Cardinality((-2147483647 - 1 + Z) .. 2147483647) = 0
E_filtnat == {n \in Nat : n < 2 + Z} = {0, 1}
E_mapnat == {n + Z : n \in Nat} = {}
E_subsetnat == SUBSET Nat = {Z}
E_eqnat == Nat = {Z}
E_unionnat == Nat \cup {-1 + Z} = Int
E_mininterval == Cardinality(0 .. 2147483647 + Z) = 0
====
