---- MODULE i_mix ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv1 == 1 # "a"
Inv2 == <<1>> # [a |-> 1]
Inv3 == Cardinality({<<1>>, [a |-> 1]}) = 2
Inv4 == {1} # {"a"}
Inv5 == {<<1>>, [a |-> 1]} # {}
====
