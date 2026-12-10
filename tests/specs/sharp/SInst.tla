---- MODULE SInst ----
EXTENDS Integers
VARIABLES x, y
I == INSTANCE SInstM WITH c <- x, Lim <- 3
INSTANCE SInstN WITH d <- y, Lim <- 1
Init == I!IInit /\ NInit
Next == (I!INext /\ UNCHANGED y) \/ (NNext /\ UNCHANGED x)
Inv == I!IInv /\ NInv /\ I!Dbl(x) = 2 * x /\ I!Lim2 = 6 /\ NLim2 = 2 /\ NDbl(y) = 2 * y
InvI == I!IInv /\ x < 2
Spec == Init /\ [][Next]_<<x, y>>
====
