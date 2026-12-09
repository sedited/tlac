---- MODULE s_inner ----
EXTENDS Naturals
CONSTANT N, S
VARIABLE x, w
Init == x \in S /\ w = 0
Next == \/ x < N /\ x' = x + 1 /\ UNCHANGED w
        \/ w < 2 /\ w' = w + 1 /\ UNCHANGED x
Spec == Init /\ [][Next]_<<x, w>> /\ WF_<<x, w>>(Next)
Inv == x \in Nat /\ x <= N
Live == <>(x = N)
====
