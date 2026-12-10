---- MODULE iv_state ----
EXTENDS Naturals
VARIABLE x
Init == x = 0 .. 2
Next == x' = x
Inv == x = {}
====
