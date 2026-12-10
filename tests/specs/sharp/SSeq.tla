---- MODULE SSeq ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
Sq0 == IF Z = 0 THEN <<>> ELSE <<1>>
RECURSIVE Rev(_), SeqSum(_)
Rev(s) == IF s = <<>> THEN <<>> ELSE Rev(Tail(s)) \o <<Head(s)>>
SeqSum(s) == IF s = <<>> THEN 0 ELSE Head(s) + SeqSum(Tail(s))
Q1 == Len(<<1 + Z, 2, 3>>) = 3
Q2 == <<1 + Z>> \o <<2>> = <<1, 2>>
Q3 == Append(<<1 + Z>>, 2) = <<1, 2>>
Q4 == Head(<<1 + Z, 2>>) = 1
Q5 == Tail(<<1 + Z, 2>>) = <<2>>
Q6 == SubSeq(<<1 + Z, 2, 3>>, 2, 3) = <<2, 3>>
Q7 == SubSeq(<<1 + Z, 2, 3>>, 2, 1) = <<>>
Q8 == SubSeq(<<1 + Z, 2, 3>>, 4, 3) = <<>>
Q9 == SubSeq(<<1 + Z>>, 5, 2) = <<>>
Q10 == SelectSeq(<<1 + Z, 2, 3, 4>>, LAMBDA e : e % 2 = 0) = <<2, 4>>
Q11 == SelectSeq(<<>>, LAMBDA e : e > Z) = <<>>
Q12 == <<1 + Z, 2>> \in Seq({1, 2})
Q13 == <<>> \in Seq({Z})
Q14 == ~(<<3 + Z>> \in Seq({1, 2}))
Q15 == Len(<<>>) = Z
Q16 == <<>> \o <<1 + Z>> = <<1>>
Q17 == Tail(<<1 + Z>>) = <<>>
Q18 == <<1 + Z, 2>> # <<2, 1>>
Q19 == <<1 + Z, 2>>[2] = 2
Q20 == Append(<<>>, <<Z>>) = <<<<0>>>>
Q21 == <<1 + Z, 2>> \in Seq(Nat)
Q22 == [y \in 1 .. 2 |-> y + Z] \in Seq(Nat)
Q23 == ~([y \in 0 .. 1 |-> y + Z] \in Seq(Nat))
Q24 == Len([y \in 1 .. 3 |-> y + Z]) = 3
Q25 == Head([y \in 1 .. 3 |-> y + Z]) = 1
Q26 == <<"a", 1 + Z>> \o <<TRUE>> = <<"a", 1, TRUE>>
Q27 == SubSeq(<<1 + Z, 2, 3>>, 1, 0) = <<>>
Q28 == SubSeq(<<1 + Z, 2, 3>>, 1, 3) = <<1, 2, 3>>
Q29 == \A s \in {<<1 + Z>>, <<>>} : Len(s) <= 1
Q30 == Rev(<<1 + Z, 2, 3>>) = <<3, 2, 1>>
Q31 == SeqSum(<<1 + Z, 2, 3>>) = 6
Q32 == <<1 + Z, 2>> = <<1, 2>>
Q33 == [s \in {<<1 + Z>>} |-> Len(s)][<<1>>] = 1
Q34 == Append(<<1 + Z>>, "a")[2] = "a"
Q35 == <<1 + Z>> \in Seq(Nat \ {0})
Q36 == DOMAIN <<1 + Z, 2>> = {1, 2}
Q37 == <<1, 2>> \in Seq(1 .. 2 + Z) /\ ~(<<1, 3>> \in Seq(1 .. 2 + Z))
Q38 == SubSeq(<<1 + Z, 2, 3>>, 3, 3) = <<3>>
Q39 == Len(SubSeq(<<1 + Z, 2, 3>>, 2, 2)) = 1
Q40 == SelectSeq(<<1 + Z, 2>>, LAMBDA e : FALSE) = <<>>
E_headempty == Head(Sq0) = 0
E_tailempty == Tail(Sq0) = <<>>
E_subseqlo == SubSeq(<<1 + Z, 2, 3>>, 0, 1) = <<>>
E_subseqhi == SubSeq(<<1 + Z, 2, 3>>, 1, 4) = <<>>
E_subseqlo2 == SubSeq(<<1 + Z, 2, 3>>, 4, 4) = <<>>
E_appendint == Append(1 + Z, 2) = <<>>
E_concatint == <<1>> \o (1 + Z) = <<>>
E_concatint1 == (1 + Z) \o <<1>> = <<>>
E_lenint == Len(1 + Z) = 0
E_lenset == Len({1 + Z}) = 0
E_lenrec == Len([a |-> 1 + Z]) = 0
E_headint == Head(1 + Z) = 0
E_tailint == Tail(1 + Z) = 0
E_headrec == Head([a |-> 1 + Z]) = 0
E_enumseq == \E s \in Seq({1 + Z}) : Len(s) = 1
E_cardseq == Cardinality(Seq({1 + Z})) = 0
E_seqint == Seq(1 + Z) = {}
E_seqmem == <<1 + Z>> \in Seq(1 + Z)
E_selnb == SelectSeq(<<1 + Z>>, LAMBDA e : e) = <<>>
E_selint == SelectSeq(1 + Z, LAMBDA e : TRUE) = <<>>
E_subseqstr == SubSeq(<<1 + Z>>, "a", 1) = <<>>
E_subseqint == SubSeq(1 + Z, 1, 1) = <<>>
E_seqeq == Seq({1 + Z}) = {}
E_headfcn == Head([y \in 0 .. 1 |-> y + Z]) = 0
E_lenfcn == Len([y \in 0 .. 1 |-> y + Z]) = 0
E_appendfcn == Append([y \in 0 .. 1 |-> y + Z], 1) = <<>>
E_concatfcn == [y \in 2 .. 3 |-> y + Z] \o <<1>> = <<>>
E_seqmemint == 1 + Z \in Seq({1})
E_seqmemset == {1 + Z} \in Seq({1})
====
