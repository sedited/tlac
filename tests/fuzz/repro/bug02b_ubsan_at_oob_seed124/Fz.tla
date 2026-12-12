---- MODULE Fz ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, TLC
VARIABLES x1
vars == <<x1>>
D1 == {v1 \in {v2 \in {1 : v3 \in {}} : TRUE} : (LET L4 == 0 IN TRUE)}
D2 == {(\E v5 \in (IF FALSE THEN {3, (-1)} ELSE (Cardinality({}) .. Cardinality((0 .. 3)))) : (3 > 0))}
Op3(a6) == (IF (ToString(FALSE) = ToString((1 < 0))) THEN Cardinality(UNION ({{}})) ELSE [v7 \in (1..65) |-> (v7 % 7)][65])
TypeOK == x1 \in {"a", "b", "c"}
Init == ((x1 \in {v8 \in {"a", "b", "c"} : ([[a |-> 2, b |-> TRUE] EXCEPT !.b = @, !.a = @].b \/ (ToString(<<FALSE, FALSE>>) = ToString(<<FALSE, FALSE>>)))}))
A1 == ((x1' = ToString(<<(CASE TRUE -> 0 [] FALSE -> (1 \div 0)), 2>>)) /\ (x1' \in {"a", "b", "c"}) /\ ({v9 \in {2, 3} : ("" \in {"a", "b"})} = {}))
A2 == (\E v10 \in {TRUE, FALSE} : ([((x1' \in {"a", "b", "c"}))]_vars))
A3 == ((ToString((CHOOSE v11 \in BOOLEAN : TRUE)) = ToString(FALSE)) /\ UNCHANGED x1)
Next == A1 \/ A2 \/ A3
Inv1 == ((CASE (x1 = x1) -> ((ToString(<<0, FALSE>>) # ToString(<<(-1), TRUE>>)) /\ FALSE /\ ({"a", "b", "c"} \subseteq {"s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9", "s10", "s11", "s12", "s13", "s14", "s15", "s16", "s17", "s18", "s19", "s20", "s21", "s22", "s23", "s24", "s25", "s26", "s27", "s28", "s29", "s30", "s31", "s32", "s33", "s34", "s35", "s36", "s37", "s38", "s39", "s40", "s41", "s42", "s43", "s44", "s45", "s46", "s47", "s48", "s49", "s50", "s51", "s52", "s53", "s54", "s55", "s56", "s57", "s58", "s59", "s60", "s61", "s62", "s63", "s64", "s65"})) [] OTHER -> (ToString(UNION ({})) # ToString({<<1, "b">>, <<(-1), "s0">>}))) \/ (x1 = x1) \/ (IF (ENABLED ((\E v20 \in {0, 2} : TRUE) /\ (x1' = ToString("c")) /\ (x1' \in {"a", "b", "c"}))) THEN (LET L21(p22) == ([a |-> 0, b |-> TRUE] = [a |-> 1, b |-> FALSE]) IN L21((LET L23 == (IF (IF FALSE THEN TRUE ELSE TRUE) THEN (IF TRUE THEN (IF (FALSE => [a |-> FALSE]["z"]) THEN (IF TRUE THEN (IF (IF TRUE THEN TRUE ELSE TRUE) THEN (IF (ENABLED (([a |-> "", b |-> ""] \in {[a |-> "", b |-> "c"], [a |-> "c", b |-> "s64"]}) /\ UNCHANGED x1)) THEN (IF (FALSE # FALSE) THEN (IF (FALSE <=> TRUE) THEN (IF TRUE THEN (LET L24(p25) == Cardinality({}) IN L24(x1)) ELSE 1) ELSE 1) ELSE Op3(ToString((CASE FALSE -> 2 [] FALSE -> 0 [] OTHER -> (-1))))) ELSE 2) ELSE 2) ELSE 2) ELSE (IF (CASE TRUE -> (CHOOSE v26 \in BOOLEAN : TRUE) [] FALSE -> (CHOOSE v27 \in {} : TRUE)) THEN ((IF (Len(<<1, 3>>) > 0) THEN Head(<<1, 3>>) ELSE 2) - 2147483646) ELSE (2147483647 + 1))) ELSE (LET L28 == (ToString([a |-> TRUE, b |-> 0]) = ToString([a |-> FALSE, b |-> 1])) IN (IF FALSE THEN (1 % 0) ELSE 0))) ELSE [v29 \in (1..65) |-> (v29 % 7)][64]) IN L23))) ELSE (([a |-> FALSE, b |-> TRUE] # [a |-> TRUE, b |-> FALSE]) <=> ({x1} \subseteq {"a"}))))
Live == [](((\E <<v32, v33>> \in {<<70, 0>>, <<2, (-1)>>, <<1, 2>>} : TRUE) /\ (x1 # "")) => <>((DOMAIN ([v36 \in BOOLEAN |-> 2]) \subseteq {TRUE}) /\ (x1 # "c")))
Spec == Init /\ [][Next]_vars /\ SF_vars(A2) /\ WF_vars(Next)
====
