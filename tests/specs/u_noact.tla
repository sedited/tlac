---- MODULE u_noact ----
VARIABLE x
Init == x = 1
Next == \E v \in {} : UNCHANGED x
Init0 == x \in {}
====
