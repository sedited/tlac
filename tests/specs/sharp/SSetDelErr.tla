---- MODULE SSetDelErr ----
EXTENDS Integers, Sequences
VARIABLE x

InitInt == x = 42
InitSeq == x = <<1, 2>>
Next == (x \ {1}) # {} /\ x' = x
====
