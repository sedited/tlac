---- MODULE SSeqBuiltinOp ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
ApplySort(s, Op(_, _)) == SortSeq(s, Op)
ApplySel(s, P(_)) == SelectSeq(s, P)
InvSortEq == SortSeq(<<2 + x, 1>>, =) = <<2 + x, 1>>
InvSortHofEq == ApplySort(<<2 + x, 1>>, =) = <<2 + x, 1>>
InvSortEqLen1 == SortSeq(<<1 + x>>, =) = <<1 + x>> /\ SortSeq(<<>>, =) = <<>>
InvSelNot == SelectSeq(IF x = 0 THEN <<TRUE, FALSE>> ELSE <<FALSE>>, ~) = <<FALSE>>
InvSelHofNot == ApplySel(IF x = 0 THEN <<TRUE, FALSE>> ELSE <<FALSE>>, ~) = <<FALSE>>
InvSelIsFin == SelectSeq(IF x = 0 THEN <<{1}>> ELSE <<{2}>>, IsFiniteSet) = IF x = 0 THEN <<{1}>> ELSE <<{2}>>
InvSelEmpty == SelectSeq(IF x = 0 THEN <<>> ELSE <<>>, ~) = <<>> /\ SelectSeq(IF x = 0 THEN <<>> ELSE <<>>, IsFiniteSet) = <<>>
InvOkWrappers ==
  LET c(a, b) == a = b
      p(a) == ~a
  IN /\ SortSeq(<<2 + x, 1>>, c) = <<2 + x, 1>>
     /\ SelectSeq(IF x = 0 THEN <<TRUE, FALSE>> ELSE <<FALSE>>, p) = <<FALSE>>
     /\ SortSeq(<<2 + x, 1>>, LAMBDA a, b : a < b) = <<1, 2 + x>>
     /\ SortSeq(<<2 + x, 1>>, <) = <<1, 2 + x>>
====
