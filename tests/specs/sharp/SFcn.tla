---- MODULE SFcn ----
EXTENDS Integers, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
f == <<1 + Z, 2>>
r == [a |-> Z, c |-> [d |-> Z]]
Fact[n \in 0 .. 12] == IF n = 0 THEN 1 ELSE n * Fact[n - 1]
Fib[n \in Nat] == IF n < 2 THEN n ELSE Fib[n - 1] + Fib[n - 2]
F1 == [y \in 1 .. 3 + Z |-> y * y][2] = 4
F2 == DOMAIN [y \in 1 .. 3 + Z |-> y] = 1 .. 3
F3 == [[y \in 1 .. 3 |-> y + Z] EXCEPT ![2] = @ + 10][2] = 12
F4 == [[y \in 1 .. 2 |-> [z \in 1 .. 2 |-> Z]] EXCEPT ![1][2] = 7][1][2] = 7
F5 == [[y \in 1 .. 3 |-> Z] EXCEPT ![1] = 1, ![2] = 2] = <<1, 2, 0>>
F6 == [[y \in 1 .. 3 |-> Z] EXCEPT ![1] = 1, ![1] = @ + 1][1] = 2
F7 == <<1 + Z, 2>> = [i \in 1 .. 2 |-> i]
F8 == [a |-> 1 + Z] = [y \in {"a"} |-> 1]
F9 == [a |-> 1 + Z, b |-> 2].b = 2
F10 == [a |-> 1 + Z]["a"] = 1
F11 == DOMAIN [a |-> 1 + Z, b |-> 2] = {"a", "b"}
F12 == <<>> = [y \in {} |-> 1 + Z]
F13 == <<1 + Z, "x", TRUE>>[3]
F14 == ((1 + Z) :> 2 @@ 3 :> 4)[3] = 4
F15 == ((1 + Z) :> 2 @@ 1 :> 5)[1] = 2
F16 == DOMAIN (Z :> 1 @@ 1 :> 2) = {0, 1}
F17 == Cardinality([{1 + Z, 2} -> {"a", "b", "c"}]) = 9
F18 == <<1 + Z, 1>> \in [{1, 2} -> {1}]
F19 == [y \in {1, 2} |-> y + Z] \in [{1, 2} -> 1 .. 2]
F20 == [y \in {} |-> Z] \in [{} -> {1}]
F21 == [{} -> {Z}] = {<<>>}
F22 == [{Z} -> {}] = {}
F23 == [[a |-> 1 + Z, b |-> 2] EXCEPT !.a = 5] = [a |-> 5, b |-> 2]
F24 == [[a |-> [b |-> 1 + Z]] EXCEPT !.a.b = @ * 3].a.b = 3
F25 == [[a |-> <<1 + Z, 2>>] EXCEPT !.a[2] = 9].a = <<1, 9>>
F26 == [a |-> 1 + Z] # [b |-> 1]
F27 == [a |-> 1 + Z] # [a |-> 1, b |-> 2]
F28 == <<1 + Z>> # <<1, 1>>
F29 == <<1 + Z, 2>> # <<2, 1>>
F30 == Fact[4 + Z] = 24
F31 == Fib[10 + Z] = 55
F32 == [y \in 1 .. 2, z \in {"a"} |-> y + Z][2, "a"] = 2
F33 == [<<y, z>> \in {1} \X {2} |-> y + z + Z][1, 2] = 3
F34 == [y \in 1 .. 2, z \in 1 .. 2 |-> y * z + Z][<<2, 2>>] = 4
F35 == DOMAIN [y \in 1 .. 2, z \in {"a"} |-> Z] = (1 .. 2) \X {"a"}
F36 == [a |-> 1 + Z, b |-> 2] = [b |-> 2, a |-> 1]
F37 == [[y \in 1 .. 2 |-> Z] EXCEPT ![1] = "s"][1] = "s"
F38 == [f EXCEPT ![1] = 3] = <<3, 2>>
F39 == f[1] + f[2] = 3
F40 == [a : {1 + Z}, b : {"x"}] = {[b |-> "x", a |-> 1]}
F41 == [y \in {"a", "b"} |-> 1 + Z] = [a |-> 1, b |-> 1]
F42 == (<<1 + Z, 2>> @@ <<5, 6, 7>>) = <<1, 2, 7>>
F44 == DOMAIN <<1 + Z, 2, 3>> = 1 .. 3
F45 == <<Z>> \in [1 .. 1 -> Nat]
F46 == ~([a |-> Z] \in [a : {0}, b : {1}])
F47 == [r EXCEPT !.c.d = 4].c.d = 4
F48 == [[y \in 1 .. 2 |-> <<Z, Z>>] EXCEPT ![2][1] = 1, ![2][2] = 2][2] = <<1, 2>>
F49 == LET g == [y \in 1 .. 3 |-> y + Z] IN \A y \in DOMAIN g : g[y] = y
F50 == [y \in 1 .. 3 |-> y + Z] = [y \in {3, 2, 1} |-> y]
E_mergemix == (<<1 + Z>> @@ [a |-> 2])["a"] = 2
E_appdom == [y \in 1 .. 3 |-> y + Z][4] = 0
E_apptup == <<1 + Z, 2>>[3] = 0
E_apptup0 == <<1 + Z, 2>>[0] = 0
E_appstr == <<1 + Z>>["a"] = 0
E_appint == (1 + Z)[1] = 0
E_recmiss == [a |-> 1 + Z].b = 0
E_recmiss2 == [a |-> 1 + Z]["b"] = 0
E_excmiss == [[y \in 1 .. 2 |-> Z] EXCEPT ![3] = 1] = <<0, 0>>
E_excmissrec == [[a |-> 1 + Z] EXCEPT !.b = 1] = [a |-> 1]
E_excmissnest == [[a |-> [b |-> Z]] EXCEPT !.a.c = 1] = [a |-> [b |-> 0]]
E_fneqint == [y \in {1} |-> 1 + Z] = 1
E_fneqset == <<1 + Z>> = {1}
E_recappint == [a |-> 1 + Z][1] = 0
E_fcnsetint == [{1 + Z} -> 2] = {}
E_domint == DOMAIN (1 + Z) = {}
E_fcneqmix == [a |-> 1 + Z] = <<1>>
E_excint == [(1 + Z) EXCEPT ![1] = 2] = 0
E_appseqmix == [y \in {1, 2} |-> y + Z]["a"] = 0
E_excnonfcn == [[a |-> 1 + Z] EXCEPT !.a.b = 2] = 0
E_fcnsetbig == Cardinality([1 .. 20 + Z -> 1 .. 4]) = 0
E_rectupeq == [a |-> 1 + Z] = <<>>
E_recfin == Fact[-1 + Z] = 0
E_recdom == Fact[100 + Z] = 0
E_fcninf == [y \in Nat |-> y + Z][3] = 3
E_fcninfeq == [y \in Nat |-> y + Z] = [y \in Nat |-> y]
E_atfirst == <<1 + Z>> \in [Nat -> Nat]
E_mergeint == (1 + Z) @@ <<1>> = <<1>>
====
