---- MODULE s_opsubst ----
EXTENDS Naturals
CONSTANT Snd(_, _), Lim(_)
VARIABLE x, y
MCSnd(a, b) == b = (a + 1) % 4
MCLim(a) == a < 3
Set(v, e) == v = e
Init == x = 0 /\ Set(y, 0)
Next == /\ Lim(y)
        /\ Snd(x, x')
        /\ Set(y', y + 1)
====
