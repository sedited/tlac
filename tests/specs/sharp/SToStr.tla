---- MODULE SToStr ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = IF ToString(<<"a\\b", x>>) = "<<\"a\\\\b\", " \o ToString(x) \o ">>" THEN (x + 1) % 3 ELSE 5
NextIv == x < 5 /\ x' = IF ToString(1..(2 + x)) = "1.." \o ToString(2 + x) THEN x + 1 ELSE x + 2
InvEsc == ToString([a |-> x, b |-> "q\"r"]) = "[a |-> " \o ToString(x) \o ", b |-> \"q\\\"r\"]"
InvEmpty == ToString(<<>>) = "<<>>" /\ ToString(1..0) = "{}" /\ ToString({"a", "b"}) = "{\"a\", \"b\"}"
InvFcn == ToString([y \in {} |-> x]) = "<< >>"
====
