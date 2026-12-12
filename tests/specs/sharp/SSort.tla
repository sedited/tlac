---- MODULE SSort ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
MyGt(a, b) == a > b
ApplySort(s, Op(_,_)) == SortSeq(s, Op)
InvOK ==
  /\ SortSeq(<<>>, <) = <<>>
  /\ SortSeq(<<3 + x, 1, 2, 1>>, <) = <<1, 1, 2, 3 + x>>
  /\ SortSeq(<<1, 3 + x, 2>>, >) = <<3 + x, 2, 1>>
  /\ SortSeq(<<[k |-> 2, id |-> 1], [k |-> 1, id |-> 2], [k |-> 2, id |-> 3]>>, LAMBDA a, b : a.k < b.k)
     = <<[k |-> 1, id |-> 2], [k |-> 2, id |-> 1], [k |-> 2, id |-> 3]>>
  /\ ApplySort(<<1, 2 + x, 3>>, MyGt) = <<3, 2 + x, 1>>
  /\ ApplySort(<<3, 1, 2>>, <) = <<1, 2, 3>>
  /\ SortSeq(<<2 + x, 1, 2 + x>>, <=) = <<1, 2 + x, 2 + x>>
InvNonSeq == SortSeq(1 + x, <) = <<>>
InvNonBool == SortSeq(<<2 + x, 1>>, LAMBDA a, b : a + b) = <<>>
====
