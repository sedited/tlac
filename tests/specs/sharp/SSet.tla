---- MODULE SSet ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
S1 == {1 + Z, 2} \cup {2, 3} = {1, 2, 3}
S2 == {1 + Z, 2} \cap {2, 3} = {2}
S3 == {1 + Z, 2} \ {2, 3} = {1}
S4 == {1 + Z, 1} = {1}
S5 == {2, 1 + Z} = {1, 2}
S6 == Cardinality({1 + Z, 1, 2}) = 2
S7 == SUBSET {Z, 1} = {{}, {0}, {1}, {0, 1}}
S8 == SUBSET {} = {{}} /\ Z = 0
S9 == UNION {{1 + Z}, {2}, {}} = {1, 2}
S10 == UNION {} = {} /\ Z = 0
S11 == {1 + Z} \subseteq {1, 2} /\ ~({1, 3 + Z} \subseteq {1, 2})
S12 == {} \subseteq {Z}
S13 == Cardinality(SUBSET (1 .. 10 + Z)) = 1024
S14 == {y * 2 : y \in {1 + Z, 2}} = {2, 4}
S15 == {y \in 1 .. 5 + Z : y % 2 = 0} = {2, 4}
S16 == (1 + Z) \notin {} /\ ~((1 + Z) \in {})
S17 == {{1 + Z}, {}} = {{}, {1}}
S19 == {1 + Z} \X {"a", "b"} = {<<1, "a">>, <<1, "b">>}
S20 == {1} \X {} = {} /\ Z = 0
S21 == {<<y, z>> : y \in {1 + Z}, z \in {2, 3}} = {<<1, 2>>, <<1, 3>>}
S22 == {y + z : y \in {1 + Z, 2}, z \in {0, 1}} = {1, 2, 3}
S23 == {<<a, b>> \in {1 + Z, 2} \X {3} : a = 2} = {<<2, 3>>}
S24 == {y + Z : <<y, z>> \in {<<1, 2>>, <<3, 4>>}} = {1, 3}
S25 == {1 + Z} \in SUBSET {1, 2}
S26 == [a : {1 + Z, 2}] = {[a |-> 1], [a |-> 2]}
S27 == Cardinality([a : {1 + Z, 2}, b : {"x", "y", "z"}]) = 6
S29 == {} = {} /\ {Z} # {}
S30 == SUBSET {Z} \subseteq SUBSET {0, 1}
S31 == {[a |-> 1 + Z]} \cup {[a |-> 1]} = {[a |-> 1]}
S32 == {<<>>, <<1 + Z>>} \cap {<<1>>} = {<<1>>}
S33 == Cardinality({{}, {{}}, {{{}}}}) = 3 + Z
S34 == {Z} \in {{0}, {1}}
S35 == {1 + Z} \ {} = {1} /\ {} \ {1 + Z} = {}
S36 == (1 .. 3 + Z) \cap (2 .. 5) = 2 .. 3
S37 == Cardinality(UNION {1 .. 3 + Z, 2 .. 4}) = 4
S38 == {y \in SUBSET {1 + Z, 2} : Cardinality(y) = 1} = {{1}, {2}}
S39 == \A s \in SUBSET (1 .. 3 + Z) : s \subseteq 1 .. 3
S40 == {1 + Z, 2} \X {3} \X {4} = {<<1, 3, 4>>, <<2, 3, 4>>}
S41 == <<1 + Z, 2>> \in Nat \X Nat
S42 == [a |-> 1 + Z] \in [a : Nat]
S43 == {} \in SUBSET {} /\ Z = 0
S44 == SUBSET SUBSET {Z} = {{}, {{}}, {{0}}, {{}, {0}}}
E_eqint == {1 + Z} = 1
E_inint == 1 \in 2 + Z
E_subint == {1} \subseteq 1 + Z
E_cupint == {1} \cup (1 + Z) = {}
E_capint == {1} \cap (1 + Z) = {}
E_diffint == {1} \ (1 + Z) = {}
E_subsetint == SUBSET (1 + Z) = {}
E_unionint == UNION {1 + Z} = {}
E_unionint2 == UNION (1 + Z) = {}
E_cardint == Cardinality(1 + Z) = 0
E_mapnonset == {y : y \in 1 + Z} = {}
E_filtnonset == {y \in 1 + Z : TRUE} = {}
E_existsnonset == \E y \in 1 + Z : TRUE
E_xint == {1} \X (1 + Z) = {}
E_eqmixed == {1 + Z} = {"a"}
E_inmixed == "a" \in {1 + Z}
E_subsetbig == Cardinality(SUBSET (1 .. 40 + Z)) = 0
E_notinint == 1 \notin 2 + Z
E_subseteqmix == {"a"} \subseteq {1 + Z}
E_cupmix == {"a"} \cup {1 + Z} = {1}
E_recset == [a : 1 + Z] = {}
E_infsubset == {1 + Z} \subseteq Nat \cup {-1}
====
