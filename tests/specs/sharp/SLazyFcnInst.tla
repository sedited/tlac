---- MODULE SLazyFcnInst ----
EXTENDS Integers
CONSTANT G
Get == G
Make(a) == [y \in {1, 2} |-> 1 \div (y - 2 + a)]
====
