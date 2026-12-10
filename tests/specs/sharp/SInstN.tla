---- MODULE SInstN ----
EXTENDS Integers
CONSTANT Lim
VARIABLE d
NInit == d = 0
NNext == d < Lim /\ d' = d + 1
NInv == d <= Lim
NDbl(v) == 2 * v
NLim2 == Lim * 2
====
