---- MODULE s_modv ----
EXTENDS Naturals
LOCAL INSTANCE s_modin
VARIABLE x
Init == x = Lim
Next == x' = x
Inv == x = 7
====
