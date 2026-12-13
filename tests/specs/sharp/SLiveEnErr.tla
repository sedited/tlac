---- MODULE SLiveEnErr ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
P_init_div0 == <>(ENABLED ((1 \div (x - x) = 0) /\ x' = 1))
P_srch_div0 == <>(x = 1 /\ ENABLED ((1 \div (x - x) = 0) /\ x' = 0))
P_init_nb == <>(ENABLED (x' = 1 /\ (x + 1)))
P_srch_nb == <>(x = 1 /\ ENABLED (x' = 0 /\ (x + 1)))
SpecWF_div0 == Spec /\ WF_x((x = 1 => (1 \div (x - x) = 0)) /\ x' = 1 - x)
A_lz == x' = (LET f == [u \in {1, 2} |-> 1 \div (u - 2 + (x - x))] IN IF f[1] = -1 /\ DOMAIN f = {1, 2} THEN 1 ELSE 0)
SpecWF_lz == Init /\ [][A_lz]_x /\ WF_x(A_lz)
P_true == <>(x = 1)
P_wf_false == WF_x(FALSE)
====
