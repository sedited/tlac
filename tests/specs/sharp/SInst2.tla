---- MODULE SInst2 ----
EXTENDS Integers
VARIABLES x, y
J(v) == INSTANCE SInstM WITH c <- v, Lim <- 2
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 4 /\ UNCHANGED y
InvJ == J(x)!IInv
I == INSTANCE SInstM WITH c <- x, Lim <- 3
K == INSTANCE SInstM WITH c <- y, Lim <- 1
Init2 == I!IInit /\ K!IInit
Next2 == (I!INext /\ UNCHANGED y) \/ (K!INext /\ UNCHANGED x)
====
