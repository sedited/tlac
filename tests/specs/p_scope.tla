---- MODULE p_scope ----
EXTENDS Naturals
CONSTANTS p1, p2, p3
VARIABLES S, a
Procs == {p1, p2, p3}
TypeOK == S \in SUBSET Procs /\ a \in 0..3
Init == S = {} /\ a = 0
Flip == \E p \in Procs :
          /\ (a' = 1 \/ a' = 2)
          /\ LET G == p \in S IN S' = IF G THEN S \ {p} ELSE S \cup {p}
Count == \E p \in Procs :
           LET RECURSIVE F(_)
               F(n) == IF n = 0 THEN 0 ELSE F(n - 1) + (IF p \in S THEN 1 ELSE 0)
           IN /\ a' = F(3)
              /\ S' = S \ {p}
Next == Flip \/ Count
====
