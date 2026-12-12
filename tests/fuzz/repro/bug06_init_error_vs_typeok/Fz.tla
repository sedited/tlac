---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
VARIABLES x1, x2
vars == <<x1, x2>>
Sel1(a1, a2, a3) == (IF a1 THEN a2 ELSE a3)
Op2(a4) == Cardinality((IF (<<2, 3>> \in {0}) THEN {[a |-> 0, b |-> "s64"], [a |-> 2, b |-> ""]} ELSE [a : {0, 1, 3}, b : {"a", "b"}]))
D3 == <<x1, x1>>
D4 == <<ToString((IF TRUE THEN [v5 \in 0..1 |-> FALSE] ELSE [a |-> [v6 \in 0..1 |-> TRUE]]["z"])), (ToString(Op2(0)) # ToString(0))>>
TypeOK == x1 \in 0..1 /\ x2 \in UNION {[1..n -> {"a", "b", "c"}] : n \in 0..2}
Init == ((x1 = (CHOOSE v7 \in {2, 1, (-1)} : (\A v8 \in {[a |-> FALSE, b |-> FALSE], [a |-> TRUE, b |-> FALSE], [a |-> FALSE, b |-> FALSE]} : TRUE))) /\ (x2 \in UNION {[1..n -> {"a", "b", "c"}] : n \in 0..2}))
A1 == ((x1' \in 0..1) /\ (IF (LET L9 == [v10 \in (0..1) |-> TRUE][9] IN ("a" \notin {"", "a"})) THEN (x2' = Tail(x2)) ELSE (x2' = x2)) /\ (x2' \in UNION {[1..n -> {"a", "b", "c"}] : n \in 0..2}))
A2 == (\E v11 \in ({FALSE, FALSE, TRUE} \cap {FALSE, FALSE}) : ([(UNCHANGED x1 /\ (x2' \in {v12 \in UNION {[1..n -> {"a", "b", "c"}] : n \in 0..2} : (IF (CHOOSE v13 \in BOOLEAN : TRUE) THEN (x1 \in {0}) ELSE ({v14 \in BOOLEAN : v14} # {}))}))]_x2))
Next == A1 \/ A2
Inv1 == (~((x2 = Tail(x2))))
Inv2 == (~((x1 = (-1)) /\ (x2 = <<"">>)))
Inv3 == (~((x1 = 1)))
Constr == (ENABLED ((<<1, 0>> = <<"a", "b">>) /\ (x1' = x1) /\ (x1' \in 0..1) /\ (x2' = Append(<<"", "">>, "c")) /\ (x2' \in UNION {[1..n -> {"a", "b", "c"}] : n \in 0..2})))
Live == []<><<Next>>_vars
Spec == Init /\ [][Next]_vars /\ WF_vars(A2) /\ WF_vars(A1 \/ A2)
====
