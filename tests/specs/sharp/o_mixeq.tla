---- MODULE o_mixeq ----
VARIABLE x
Init == x = 0
Next == UNCHANGED x
RecLeft == [a |-> 0, b |-> 0] # <<"a">>
InRec == <<"a">> \notin {[a |-> 0, b |-> 0]}
StrLit == ("" \notin {<<0, 0>>, ""}) \/ UNCHANGED x
LS == {<<0, 0>>, ""}
StrDef == \E y \in {0} : ("" \notin LS) \/ x' = y
====
