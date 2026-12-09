---- MODULE a_choose ----
CONSTANTS M1, M2, M3
VARIABLE x
S == {"zeta", "alpha", "mid", "b"}
R == {[a |-> 2, b |-> "q"], [a |-> 1, b |-> "z"], [b |-> "b", a |-> 1], [c |-> 0]}
Init == x = <<CHOOSE s \in S : TRUE, CHOOSE s \in S : s # "zeta", CHOOSE r \in R : TRUE, CHOOSE r \in R \ {[c |-> 0]} : r.a = 1, CHOOSE m \in {M3, M1, M2} : TRUE, CHOOSE m \in {M2, M3} : TRUE>>
Next == UNCHANGED x
Inv == x = <<>>
====
