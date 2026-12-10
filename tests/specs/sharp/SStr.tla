---- MODULE SStr ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANTS A, B, MS, N, T1v
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
Str(s) == IF x = 0 \/ x = 1 THEN s ELSE s
T1 == Str("abc") = "abc"
T2 == Str("a") # "b"
T3 == Str("a") \in STRING
T4 == {Str("a"), "b"} = {"b", "a"}
T5 == Str("") = ""
T6 == Str(A) = A
T7 == Str(A) # B
T8 == A \in MS
T9 == Cardinality(MS) = 3 + Z
T10 == (CHOOSE m \in MS : TRUE) \in MS
T11 == [m \in MS |-> Z][A] = 0
T12 == {Str(A), B} \subseteq MS
T13 == Str(A) # "A"
T14 == Str(A) # 1
T15 == ~(Str(A) = 1)
T16 == "a" \in {Str(A), "a"}
T17 == {Str(A)} # {1}
T18 == [a |-> A, b |-> "A"].a = A
T19 == N + Z = 3
T20 == Str(TRUE) \in BOOLEAN
T21 == BOOLEAN = {FALSE, Str(TRUE)}
T22 == Str(TRUE) # FALSE
T23 == Str("ab") \o "c" = "abc"
T24 == Len(Str("abc")) = 3
T25 == Str(A) \in {A, 1, "x"}
T26 == <<Str(A), 1>> # <<"A", 1>>
T27 == Str("a") # 1
T28 == "a" # Str(TRUE)
E_strlt == Str("a") < "b"
E_strint == Str("a") = 1
E_strplus == Str("a") + 1 = 0
E_enumstr == \E s \in STRING : s = Str("a")
E_cardstr == Cardinality(STRING) = 0
E_mvlt == Str(A) < B
E_mvplus == Str(A) + 1 = 0
E_boolint == Str(TRUE) = 1
E_boolstr == Str(TRUE) = "TRUE"
E_mvapp == Str(A)[1] = 0
E_strapp == Str("abc")[1] = "a"
E_strhead == Head(Str("abc")) = "a"
E_strdom == DOMAIN Str("abc") = 1 .. 3
E_strseq == Str("abc") \in Seq(STRING)
E_strappend == Append(Str("ab"), "c") = "abc"
E_strsubseq == SubSeq(Str("abc"), 1, 2) = "ab"
E_strtail == Tail(Str("abc")) = "bc"
E_strtup == Str("ab") = <<"a", "b">>
E_tmv == Str(T1v) = 1
E_tmv2 == Str(T1v) = "x"
E_tmv3 == Str(T1v) # Str(A)
E_tmvset == Str(T1v) \in {1, 2}
E_strappnon == Append(Str("ab"), 1) = 0
E_strcattup == Str("ab") \o <<"c">> = 0
E_strheadempty == Head(Str("")) = 0
E_strsubout == SubSeq(Str("abc"), 2, 4) = "bc"
T29 == Len(Str("ab") \o "cd") = 4 /\ Head(Tail(Tail(Str("ab") \o "cd"))) = "c"
T30 == <<"x">> \o Str("ab") = <<"x", "a", "b">>
T31 == SubSeq(Str("abc"), 3, 2) = ""
T32 == ~(Str("abc") \in Seq({"a", "b"}))
T33 == (CHOOSE s \in {Str("ab") \o "y", "zz"} : TRUE) = "zz"
T34 == Tail(Str("a")) = ""
T35 == Str("") \in Seq({})
T36 == Len(<<>> \o Str("ab")) = 2
T37 == Str("ab") \o "x" = "abx" /\ Append(Str("ab"), "x") = Str("a") \o "bx"
T38 == Tail(Append(Str("ab"), "c")) = "bc"
T39 == Str(1) \in {1, "x"}
E_strmixsecond == Str("x") \in {1, "x"}
T40 == LET s == {A, 1, "x"} IN Str(A) \in s
T41 == Str("x") \notin {"y", "z"} /\ ~(Str(A) \notin {A, 1})
====
