---- MODULE q_radix ----
EXTENDS Naturals
VARIABLES a, b, c, d, e, f, g, h, i, j, k
vars == <<a, b, c, d, e, f, g, h, i, j, k>>
D == 0..4
TypeOK == a \in D /\ b \in D /\ c \in D /\ d \in D /\ e \in D /\ f \in D /\ g \in D /\ h \in D /\ i \in D /\ j \in D /\ k \in D
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0 /\ e = 0 /\ f = 0 /\ g = 0 /\ h = 0 /\ i = 0 /\ j = 0 /\ k = 0
Next == /\ a' = (a + 1) % 5
        /\ b' = IF a = 4 THEN (b + 1) % 5 ELSE b
        /\ k' = IF a = 4 /\ b = 4 THEN (k + 1) % 5 ELSE k
        /\ c' = IF k = 4 THEN 1 ELSE 0
        /\ UNCHANGED <<d, e, f, g, h, i, j>>
====
