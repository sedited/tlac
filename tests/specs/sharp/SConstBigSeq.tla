---- MODULE SConstBigSeq ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
D2(s) == s \o s
D(s) == s \o s \o s \o s \o s \o s \o s \o s
Init == x = 0
Next == x' = x
InvLive == x >= 0
  /\ ([i \in 1..50000 |-> i])[50000] = 50000
  /\ Len([i \in 1..50000 |-> i] \o <<0>>) = 50001
  /\ Len(Append([i \in 1..50000 |-> i], 0)) = 50001
  /\ (LET s0 == [i \in 1..256 |-> i]
          s1 == s0 \o s0
          s2 == s1 \o s1
          s3 == s2 \o s2
          s4 == s3 \o s3
          s5 == s4 \o s4
          s6 == s5 \o s5
          s7 == s6 \o s6
      IN Len(s7) = 32768)
InvDeadHuge == x >= 0
  /\ (IF x = 1 THEN Len([i \in 1..500000000 |-> i] \o <<0>>) ELSE 0) = 0
  /\ (IF x = 1 THEN Len(Append([i \in 1..500000000 |-> i], 0)) ELSE 0) = 0
  /\ (IF x = 1 THEN Len(SubSeq([i \in 1..500000000 |-> i], 1, 500000000)) ELSE 0) = 0
  /\ (IF x = 1 THEN Len(Tail([i \in 1..500000000 |-> i])) ELSE 0) = 0
  /\ (IF x = 1 THEN Head([i \in 1..500000000 |-> i]) ELSE 0) = 0
  /\ (IF x = 1 THEN [[i \in 1..500000000 |-> i] EXCEPT ![1] = 2][1] ELSE 0) = 0
  /\ (IF x = 1 THEN Len(D(D(D(D(D(D(D(D(D(D(<<1, 2>>))))))))))) ELSE 0) = 0
  /\ (IF x = 1 THEN Len(D(D(D(D(D(D(D(D(D(D("ab"))))))))))) ELSE 0) = 0
  /\ (IF x = 1 THEN (LET s0 == [i \in 1..1000 |-> i]
                         s1 == s0 \o s0
                         s2 == s1 \o s1
                         s3 == s2 \o s2
                         s4 == s3 \o s3
                         s5 == s4 \o s4
                         s6 == s5 \o s5
                         s7 == s6 \o s6
                     IN Len(s7)) ELSE 0) = 0
  /\ (IF x = 1 THEN (LET s0 == <<1, 2>>
                         s1 == D2(s0)
                         s2 == D2(s1)
                         s3 == D2(s2)
                         s4 == D2(s3)
                         s5 == D2(s4)
                         s6 == D2(s5)
                         s7 == D2(s6)
                         s8 == D2(s7)
                         s9 == D2(s8)
                         s10 == D2(s9)
                         s11 == D2(s10)
                         s12 == D2(s11)
                         s13 == D2(s12)
                         s14 == D2(s13)
                         s15 == D2(s14)
                         s16 == D2(s15)
                         s17 == D2(s16)
                         s18 == D2(s17)
                         s19 == D2(s18)
                         s20 == D2(s19)
                     IN Len(s20)) ELSE 0) = 0
InvToStrBig == x >= 0 /\ (IF x = 1 THEN ToString(LET t0 == <<1, 2, 3, 4>>
                                                      t1 == <<t0, t0, t0, t0>>
                                                      t2 == <<t1, t1, t1, t1>>
                                                      t3 == <<t2, t2, t2, t2>>
                                                      t4 == <<t3, t3, t3, t3>>
                                                      t5 == <<t4, t4, t4, t4>>
                                                      t6 == <<t5, t5, t5, t5>>
                                                      t7 == <<t6, t6, t6, t6>>
                                                      t8 == <<t7, t7, t7, t7>>
                                                      t9 == <<t8, t8, t8, t8>>
                                                      t10 == <<t9, t9, t9, t9>>
                                                      t11 == <<t10, t10, t10, t10>>
                                                      t12 == <<t11, t11, t11, t11>>
                                                      t13 == <<t12, t12, t12, t12>>
                                                  IN t13) ELSE "ok") = "ok"
====
