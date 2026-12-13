---- MODULE SAnyCmp ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
E1 == Any = Any
E2 == {Any} = {Any}
E3 == [a |-> Any] = [a |-> Any]
E4 == Any \in {1, 2}
E5 == Any \in {Any}
E6 == <<Any>> = <<Any>>
E7 == LET a == {x, Any} IN a = a
Ok == /\ [a |-> Any].a \in Any
      /\ <<Any, 1>>[2] = 1
====
