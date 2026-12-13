---- MODULE SConstImpureSub ----
EXTENDS Integers, TLC
CONSTANT F(_), C
SRand == ToString(F({1, 2})) \in {"1", "2"}
STime == ToString(C) # ""
====
