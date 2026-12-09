---- MODULE h_seq ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<SubSeq(<<1,2,3>>, 2, 1), SubSeq(<<1,2,3>>, 1, 0), SubSeq(<<1,2,3>>, 3, 3), SubSeq(<<1,2,3>>, 5, 4), Append(<<>>, 1), <<1>> \o <<>>, <<>> \o <<>>, Tail(<<1>>), Len(<<>> \o <<2>>)>>
Next == UNCHANGED s
Inv == s = <<>>
Inv2 == SubSeq(<<1,2,3>>, 2, 5) = <<2,3>>
Inv3 == Tail(<<>>) = <<>>
Inv4 == SubSeq(<<1,2,3>>, 0, 1) = <<1>>
====
