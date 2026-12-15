---- MODULE SLazyMemoRel ----
EXTENDS Naturals
VARIABLE x

Init == x = 0

Check ==
  LET s == {i \in 1..5 : i > x}
      f == [k \in 1..2 |->
              IF k = 0 THEN 1 \div 0
              ELSE \A j \in 1..2 :
                     IF j = 1 THEN x + 1 \in s
                     ELSE LET junk == {i \in 50..60 : i > 50 + x}
                          IN junk # {99} /\ x + 1 \in s]
  IN f[1] /\ f = [k \in 1..2 |-> TRUE]

Next == x < 2 /\ Check /\ x' = x + 1

Inv == Check
====
