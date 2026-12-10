---- MODULE BQ ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
Q1 == \E s \in SUBSET (Nat \cup {Z}) : FALSE
Q2 == \E f \in [{1} -> Nat] : FALSE
Q3 == \E t \in {1} \X Nat : FALSE
Q4 == \E r \in [a : Nat] : FALSE
Q5 == \E y \in Nat \cup {Z} : FALSE
Q7 == \E y \in SUBSET (1 + Z) : FALSE
====
