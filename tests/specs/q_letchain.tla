---- MODULE q_letchain ----
EXTENDS Naturals, FiniteSets
CONSTANTS N
VARIABLES c, st
A == 1..N
TypeOK == c \in [A -> {"-", "F", "B"}] /\ st \in [A -> 0..N]
Norm(f) == [q \in A |-> IF f[q] = 0 THEN 0 ELSE Cardinality({r \in A : f[r] # 0 /\ f[r] <= f[q]})]
Drop0(f, S) == Norm([q \in A |-> IF q \in S THEN 0 ELSE f[q]])
Init == c = [a \in A |-> "-"] /\ st = [a \in A |-> 0]
Open == \E a \in A : c[a] = "-" /\ c' = [c EXCEPT ![a] = IF a % 2 = 0 THEN "F" ELSE "B"]
          /\ st' = Norm([st EXCEPT ![a] = N + 1])
Tick ==
  LET G1 == {a \in A : c[a] # "-" /\ st[a] = 1 /\ Cardinality({b \in A : c[b] # "-"}) > 3}
      L1 == {a \in A : c[a] # "-"} \ G1
  IN \E p \in L1 \cup {0} :
     LET s1 == Drop0(st, G1)
         s2 == IF p # 0 THEN [s1 EXCEPT ![p] = Cardinality({b \in A : s1[b] > 0}) + 1] ELSE s1
         eb == IF Cardinality({a \in L1 : c[a] = "B"}) > 1
               THEN {CHOOSE a \in {x \in L1 : c[x] = "B"} : \A b \in {x \in L1 : c[x] = "B"} : s2[a] >= s2[b]}
               ELSE {}
         ef == IF Cardinality({a \in L1 : c[a] = "F"}) > 1
               THEN {CHOOSE a \in {x \in L1 : c[x] = "F"} : \A b \in {x \in L1 : c[x] = "F"} : s2[a] <= s2[b]}
               ELSE {}
         gone == G1 \cup eb \cup ef
         cc == [a \in A |-> IF Cardinality({b \in A : b \in gone /\ b # a}) > N THEN "B" ELSE IF a \in gone THEN "-" ELSE IF a \in eb \/ a \in ef THEN "-" ELSE c[a]]
     IN /\ c' = cc
        /\ st' = Drop0(s2, gone)
Next == Open \/ Tick
====
