---- MODULE SExcAgg ----
EXTENDS Integers
VARIABLE f

Apply(Op(_), v) == Op(v)

TypeInt == f \in [1..2 -> 0..5]
InitInt == f = [i \in 1..2 |-> i]
NextScalar == f' = [f EXCEPT ![1][1] = 1]
NextLambda == f' = [f EXCEPT ![1] = Apply(LAMBDA z: @ + z, 1)]
NextSubst == f' = [f EXCEPT ![1] = (LET M == INSTANCE SExcAggM WITH v <- @ IN M!Inc)]
InvInt == f[1] <= 1

TypeEnum == f \in [1..2 -> {"a", "b"}]
InitEnum == f = [i \in 1..2 |-> "a"]
NextOot == f' = [f EXCEPT ![1] = 42, ![1] = IF @ = 42 THEN "b" ELSE "a"]
InvEnum == f[1] = "a"
====
