---- MODULE r_choose_aix ----
EXTENDS Naturals
VARIABLES dir, x
Dirs == {"L", "R"}
TypeOK == dir \in Dirs /\ x \in 0..2
Init == dir = "L" /\ x = 0
Next == /\ x < 2
        /\ dir' = CHOOSE d \in Dirs : d # dir
        /\ x' = x + 1
====
