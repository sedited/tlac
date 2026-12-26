---- MODULE SPrimedLet ----
EXTENDS Integers
VARIABLES x, z

Init == x = 0 /\ z = 1

Next ==
  LET y == x'
      w == y + 1
  IN \/ (x' = 1 /\ z' = w)
     \/ (x' = 2 /\ z' = w)

Inv == z = x + 1
Prop == [][LET y == x' IN z' = y + 1]_<<x, z>>
====
