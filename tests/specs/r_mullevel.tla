---- MODULE r_mullevel ----
EXTENDS Integers
VARIABLES cy, up
Room(e) == (IF e = -1 THEN 4 ELSE 4 - e) * 3
Buf == Room(cy)
Reached == up >= 10 - Buf
Gain(k) == IF Reached THEN 0 ELSE k
Step == (cy' - cy) * 1 = 1
D == [i \in {1} |-> up * i]
Init == cy = -1 /\ up = 0
Next == cy < 4 /\ cy' \in {cy + 1, cy + 2} /\ Step /\ \E k \in {1, 2} : up' = up + Gain(k)
Inv == D[1] = up /\ up <= 6
====
