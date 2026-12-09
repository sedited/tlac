---- MODULE s_mod ----
EXTENDS Naturals
LOCAL INSTANCE s_modin
VARIABLE x
Two == 2
Init == x = 0
Next == x < Lim /\ x' = x + Step
Inv == x # 5
====
