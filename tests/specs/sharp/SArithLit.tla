---- MODULE SArithLit ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
E_lit == 2147483648 + x = 0
====
