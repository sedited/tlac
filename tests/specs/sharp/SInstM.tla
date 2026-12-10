---- MODULE SInstM ----
EXTENDS Integers
CONSTANT Lim
VARIABLE c
IInit == c = 0
INext == c < Lim /\ c' = c + 1
IInv == c <= Lim
Dbl(v) == 2 * v
Lim2 == Lim * 2
====
