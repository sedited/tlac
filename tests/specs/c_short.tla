---- MODULE c_short ----
EXTENDS Naturals, Sequences
VARIABLE x
f == [i \in 1..2 |-> i]
Init == x = 0
Next == /\ x < 4
        /\ (x > 10 => f[x] = 1)
        /\ IF x \in DOMAIN f /\ f[x] > 0 THEN TRUE ELSE x \notin DOMAIN f
        /\ x' = x + 1
Inv == /\ (x = 99) => Head(<<>>) = 1
       /\ (FALSE /\ Head(<<>>) = 1) \/ TRUE
       /\ TRUE \/ Head(<<>>) = 1
       /\ (x \in DOMAIN f /\ f[x] > 0) \/ x \notin DOMAIN f
       /\ \A i \in {} : Head(<<>>) = i
InvErr == x < 3 \/ f[x] = 0
====
