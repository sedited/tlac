---- MODULE SChoose ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANTS A, B
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
C1 == (CHOOSE y \in 1 .. 5 + Z : y > 2) = 3
C2 == (CHOOSE y \in {3 + Z, 1, 2} : TRUE) = 1
C3 == (CHOOSE s \in SUBSET {1 + Z, 2} : Cardinality(s) = 1) = {1}
C4 == (CHOOSE r \in [a : {1 + Z, 2}] : TRUE) = [a |-> 1]
C5 == (CHOOSE y \in {"b", "a"} : Z = 0) = "a"
C6 == (CHOOSE t \in {<<2, 1>>, <<1 + Z, 2>>} : TRUE) = <<1, 2>>
C7 == (CHOOSE s \in {{2}, {1 + Z, 3}} : TRUE) = {2}
C8 == (CHOOSE y \in {1 + Z, 2} : y = 2) = 2
C9 == (CHOOSE <<a, b>> \in {1 + Z} \X {2} : TRUE) = <<1, 2>>
C10 == (CHOOSE y \in {<<>>, <<1 + Z>>} : TRUE) = <<>>
C11 == (CHOOSE f \in [{1, 2} -> {Z, 1}] : f[1] # f[2]) = <<0, 1>>
C12 == (CHOOSE b \in BOOLEAN : b) = (Z = 0)
C13 == (CHOOSE y \in {-1 + Z, 0, 1} : TRUE) = -1
C14 == (CHOOSE y \in {[a |-> 2], [a |-> 1 + Z, b |-> 0]} : TRUE) = [a |-> 2]
C15 == (CHOOSE y \in {A, B} : TRUE) = A
C16 == (CHOOSE y \in {"aa", "b", "ab"} : Z = 0) = "aa"
C17 == (CHOOSE y \in {1 + Z, "a"} : TRUE) = 1
C18 == (CHOOSE y \in {"a", A} : Z = 0) = A
C19 == (CHOOSE y \in {TRUE, 1 + Z} : TRUE) = TRUE
E_nowit == (CHOOSE y \in {1 + Z, 2} : y > 5) = 0
E_empty == (CHOOSE y \in {} : Z = 0) = 0
E_unbounded == (CHOOSE y : y = 1 + Z) = 1
E_nat == (CHOOSE n \in Nat : n > 2 + Z) = 3
E_nb == (CHOOSE y \in {1 + Z} : y) = 1
E_nonset == (CHOOSE y \in 1 + Z : TRUE) = 1
E_seq == (CHOOSE s \in Seq({1 + Z}) : Len(s) = 1) = <<1>>
====
