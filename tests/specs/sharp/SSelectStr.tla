---- MODULE SSelectStr ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
InvFilter == SelectSeq(IF Z = 0 THEN "aba" ELSE "", LAMBDA c : c = "a") = <<"a", "a">>
InvEmpty == SelectSeq(IF Z = 0 THEN "" ELSE "a", LAMBDA c : TRUE) = <<>>
InvBuiltin == SelectSeq(IF Z = 0 THEN "a" ELSE "", SUBSET) = <<>>
InvNonBool == SelectSeq(IF Z = 0 THEN "a" ELSE "", LAMBDA c : c) = <<>>
InvMethod == SelectSeq(IF Z = 0 THEN "a" ELSE "", Len) = <<>>
====
