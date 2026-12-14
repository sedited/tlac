---- MODULE SSfPrune ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A1 == x = 0 /\ x' = 1 /\ y' = y
A2 == x = 1 /\ x' = 0 /\ y' = y
Esc1 == x = 1 /\ y = 0 /\ x' = 2 /\ y' = 1
B1 == x = 2 /\ x' = 3 /\ y' = y
B2 == x = 3 /\ x' = 2 /\ y' = y
Esc2 == x = 3 /\ y = 1 /\ x' = 4 /\ y' = 2
C1 == x = 4 /\ x' = 5 /\ y' = y
C2 == x = 5 /\ x' = 4 /\ y' = y
Next == A1 \/ A2 \/ Esc1 \/ B1 \/ B2 \/ Esc2 \/ C1 \/ C2
SpecPass ==
  /\ Init
  /\ [][Next]_vars
  /\ SF_vars(A1) /\ SF_vars(A2) /\ SF_vars(Esc1)
  /\ SF_vars(B1) /\ SF_vars(B2) /\ SF_vars(Esc2)
  /\ SF_vars(C1) /\ SF_vars(C2)
SpecViol ==
  /\ Init
  /\ [][Next]_vars
  /\ SF_vars(A1) /\ SF_vars(A2) /\ SF_vars(Esc1)
  /\ SF_vars(B1) /\ SF_vars(B2)
  /\ SF_vars(C1) /\ SF_vars(C2)
Reach4 == <>(x = 4)
TabProp == ([]<>(x = 4) /\ []<>(x = 5)) \/ <>(y = 99)
====
