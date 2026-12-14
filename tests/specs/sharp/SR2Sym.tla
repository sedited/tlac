---- MODULE SR2Sym ----
EXTENDS Naturals, Integers, TLC
CONSTANTS S, s2
VARIABLES x, y
Sym == Permutations(S)
Init == x = 0 /\ y = 0
Next == (x = 0 /\ x' = s2 /\ y' = 1) \/ (x = 0 /\ x' = s2 /\ y' = 2)
Inv == IF y = 0 THEN TRUE ELSE 1 \div 0 = 0
====
