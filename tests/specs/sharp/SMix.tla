---- MODULE SMix ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
M1 == Cardinality({1 + Z, "a"}) = 2
M2 == {1 + Z, "a"} = {"a", 1}
M3 == \A e \in {1 + Z, "a"} : TRUE
M4 == "a" \in {1 + Z, "a"} \cup {2}
M5 == {<<1 + Z>>, [a |-> 1]} \ {} # {}
M6 == 1 \in {1 + Z, "a"}
M7 == {{1 + Z}, {"a"}} # {}
M8 == <<1 + Z>> \in {<<2>>, <<"a">>}
M9 == (CHOOSE s \in {<<1 + Z>>, [a |-> 1]} : TRUE) = 1
M10 == {1 + Z, TRUE} \subseteq {1, TRUE}
====
