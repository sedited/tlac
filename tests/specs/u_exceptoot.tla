---- MODULE u_exceptoot ----
EXTENDS Integers
VARIABLES x
TypeOK == x \in [1..2 -> {0, 1, 3}]
Init == x = <<0, 0>>
Next == x' \in [1..2 -> {0, 1, 3}]
Inv == x # [[v \in 1..2 |-> -1] EXCEPT ![1] = @]
====
