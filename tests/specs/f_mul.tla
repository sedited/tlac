---- MODULE f_mul ----
EXTENDS Integers
VARIABLE x
Init == x = 1
Next == x' = x * 65536
====
