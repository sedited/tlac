---- MODULE SMem ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANT M
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
Mem(S, e) == e \in S
Str(s) == IF Z = 0 THEN s ELSE s
M1 == ~(M \in Seq({1 + Z}))
M2 == ~(M \in [{1} -> {1 + Z}])
M3 == ~([b |-> 1 + Z] \in [a : {1}])
M4 == ~(<<1 + Z>> \in {1} \X {2})
M5 == "a" \in Nat \cup {"a"} \/ Z = 1
M6 == ~(M \in Int)
M7 == ~(M \in STRING)
M8 == ~(M \in {1 + Z} \X {2})
M9 == ~(<<1 + Z, 2>> \in Seq({1}))
M10 == ~(<<>> \in [a : {1 + Z}])
M11 == <<>> \in [{} -> {1 + Z}]
M12 == ~(M \in BOOLEAN)
M13 == ~(M \in Nat)
M14 == <<>> \in Seq({1 + Z})
M15 == (1 + Z) \in (IF Z = 0 THEN Nat ELSE {}) \ {0}
M16 == (IF Z = 0 THEN Nat ELSE {}) \cap {1 + Z, -1} = {1}
M17 == {-1 + Z, 1} \cap (IF Z = 0 THEN Nat ELSE {}) = {1}
M18 == ~((0 + Z) \in (IF Z = 0 THEN Nat ELSE {}) \ {0})
M19 == (1 + Z) \in Int \cap Nat
M20 == Cardinality(Nat \cap {1 + Z, 2}) = 2
M21 == {1 + Z, 2} \ Nat = {}
M22 == <<1 + Z>> \in Seq(Nat \ {0})
M23 == ~((-1 + Z) \in (IF Z = 0 THEN Nat ELSE {}) \cap Int)
M24 == (-1 + Z) \in Int \ Nat
F1 == ~IsFiniteSet(Seq(IF Z = 0 THEN {} ELSE {1}))
F2 == ~IsFiniteSet(SUBSET (IF Z = 0 THEN Nat ELSE {}))
F3 == IsFiniteSet([a : 1 .. 2 + Z])
F4 == ~IsFiniteSet((IF Z = 0 THEN Nat ELSE {}) \cup {1})
F5 == ~IsFiniteSet((IF Z = 0 THEN Nat ELSE {}) \ {1})
F6 == IsFiniteSet((IF Z = 0 THEN Nat ELSE {}) \cap {1})
F7 == ~IsFiniteSet([{1 + Z} -> (IF Z = 0 THEN Nat ELSE {})])
F8 == ~IsFiniteSet((IF Z = 0 THEN Nat ELSE {}) \X {1})
F9 == ~IsFiniteSet(Seq(IF Z = 0 THEN {1} ELSE {}))
F10 == ~IsFiniteSet((IF Z = 0 THEN Nat ELSE {}))
F11 == IsFiniteSet(SUBSET (1 .. 3 + Z))
F12 == IsFiniteSet({1 + Z} \X {2})
E_tupsubset == <<1 + Z>> \in SUBSET {1}
E_fcnstr == [i \in 1 .. 2 |-> "a"] = Str("aa")
E_cupop == Mem({1 + Z} \cup {"a"}, "a")
E_nestseq == <<"a">> \in Seq({1 + Z, "a"})
E_nestsubset == {"a"} \in SUBSET {1 + Z, "a"}
E_nestfcns == <<"a">> \in [{1} -> {1 + Z, "a"}]
E_fcns == (1 + Z) \in [{1} -> {1}]
E_rcds == (1 + Z) \in [a : {1}]
E_prod == (1 + Z) \in {1} \X {2}
E_subset == (1 + Z) \in SUBSET {1}
E_tuprcds == <<1 + Z>> \in [a : {1}]
E_rcdfcns == [a |-> 1 + Z] \in [{1} -> {1}]
E_rcdprod == [a |-> 1 + Z] \in {1} \X {2}
E_tupnat == <<>> \in Nat \/ Z = 0
E_boolint == TRUE \in Int \/ Z = 0
E_intstring == (1 + Z) \in STRING
E_rcdseq == [a |-> 1 + Z] \in Seq({1})
E_setseq == {} \in Seq({1 + Z})
E_intbool == (1 + Z) \in BOOLEAN
E_setfcns == {1 + Z} \in [{1} -> {1}]
E_setprod == {1 + Z} \in {1} \X {2}
E_diffenum == Cardinality(Nat \ {1 + Z}) = 0
E_capenum == Cardinality(Nat \cap Int) = Z
E_diffint == {1 + Z} \ 1 = {}
E_subsetmv == M \in SUBSET {1 + Z}
====
