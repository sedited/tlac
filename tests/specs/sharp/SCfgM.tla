---- MODULE SCfgM ----
EXTENDS Integers
VARIABLE x
Step == 1
Two == 2
Init == x = 0
Next == x' = (x + Step) % 6
Inv == x # 5
====
