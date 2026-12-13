---- MODULE SConstErr ----
EXTENDS Naturals
CONSTANT MX
VARIABLE x
TypeOK == x \in {0, "a", MX}
Init == x = (CHOOSE v \in {0, "a", MX} : TRUE)
Next == UNCHANGED x
====
