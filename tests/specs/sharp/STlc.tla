---- MODULE STlc ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
K1 == Cardinality({1 + Z, 2, 3}) = 3
K2 == Cardinality({}) = Z
K3 == IsFiniteSet({1 + Z, 2})
K4 == IsFiniteSet(1 .. 10 + Z)
K5 == Assert(Z = 0, "never")
K6 == Print("p", Z = 0)
K7 == PrintT(Z)
K8 == TLCEval(1 + Z) = 1
K9 == Cardinality(Permutations({1 + Z, 2, 3})) = 6
K10 == \A p \in Permutations({1 + Z, 2}) : p[p[1]] = 1
K11 == ((1 + Z) :> "a")[1] = "a"
K12 == (1 :> 2 @@ (1 + Z) :> 3)[1] = 2
K13 == Permutations({}) = {<<>>} /\ Z = 0
K14 == Cardinality(SUBSET {1 + Z, 2}) = 4
K15 == IsFiniteSet({})
K16 == Assert(TRUE, Z)
K17 == Cardinality({{1 + Z}, {1}}) = 1
K18 == Cardinality([a : {1 + Z, 2}]) = 2
E_assert == Assert(Z = 1, "boom")
E_assertint == Assert(Z = 1, 7)
E_assertnb == Assert(1 + Z, "x")
E_isfinnat == IsFiniteSet(IF Z = 0 THEN Nat ELSE {})
E_isfinint == IsFiniteSet(1 + Z)
E_isfinseq == IsFiniteSet(Seq({1 + Z}))
E_cardnat == Cardinality(Nat) = Z
E_permint == Permutations(1 + Z) = {}
E_printeq == Print(Z, 1 + Z)
E_mergeset == {1 + Z} @@ <<1>> = <<1>>
E_colonint == (1 :> 2)[2 + Z] = 0
E_permbig == Cardinality(Permutations(1 .. 10 + Z)) = 0
E_perm12 == Cardinality(Permutations(1 .. 12 + Z)) = 0
R_tostring == ToString(1 + Z) = "1"
R_tlcget == TLCGet("level") > Z
R_tlcset == TLCSet(1, Z)
R_random == RandomElement({1 + Z}) = 1
R_any == (1 + Z) \in Any
R_javatime == JavaTime > Z
R_sortseq == SortSeq(<<2 + Z, 1>>, LAMBDA a, b : a < b) = <<1, 2>>
R_printstate == Z = 0
NextAssert == x' = 1 - x /\ Assert(x = 0, <<"bad", x>>)
InitAssert == x = 0 /\ Assert(FALSE, "init")
====
