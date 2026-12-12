---- MODULE SSortStr ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
OkConst == SortSeq("ba", LAMBDA a, b : a = "a") = <<"a", "b">>
OkVar == SortSeq(IF x = 0 THEN "ba" ELSE "ab", LAMBDA a, b : a = "a") = <<"a", "b">>
BadLt == SortSeq(IF x = 0 THEN "ab" ELSE "ba", <) = "ab"
====
