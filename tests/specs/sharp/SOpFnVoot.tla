---- MODULE SOpFnVoot ----
EXTENDS Integers
VARIABLE x

M == INSTANCE SOpFnVootM WITH c <- 0

TypeInt == x \in 0..2
CheckInt(v) == x >= 0
InitInt == x = 0
NextInt == (x' = -1 /\ ~CheckInt(0)') \/ UNCHANGED x
NextSubst == (x' = -1 /\ ~M!Check(0)') \/ UNCHANGED x

TypeEnum == x \in {"a", "b"}
InDom(v) == x \in {"a", "b"}
InitEnum == x = "a"
NextEnum == x' = 42 /\ ~InDom(0)'
====
