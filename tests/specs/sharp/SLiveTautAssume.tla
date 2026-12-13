---- MODULE SLiveTautAssume ----
EXTENDS Integers
VARIABLES x
ASSUME FALSE
Init == x = 0
Next == x' = 1 - x
Spec == Init /\ [][Next]_x
Prop == <>[]TRUE => TRUE
====
