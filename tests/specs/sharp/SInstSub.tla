---- MODULE SInstSub ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
doneExpr == x = 2 /\ y = 1
badDoneExpr == x >= 1 /\ y = 0
Init == x = 0 /\ y = 0
IncX == x < 2 /\ y = 0 /\ x' = x + 1 /\ UNCHANGED y
Mark == x = 2 /\ y = 0 /\ y' = 1 /\ UNCHANGED x
Next == IncX \/ Mark
Spec == Init /\ [][Next]_vars /\ WF_vars(Mark)
SpecNoFair == Init /\ [][Next]_vars
Abs == INSTANCE SInstAbs WITH a <- x, done <- doneExpr
BadAbs == INSTANCE SInstAbs WITH a <- x, done <- badDoneExpr
Ch == INSTANCE SInstChain WITH u <- x, d <- doneExpr
P(v, w) == INSTANCE SInstAbs WITH a <- v, done <- w
RefSpec == Abs!Spec
RefInv == Abs!Inv
RefLive == Abs!Live
BadRefSpec == BadAbs!Spec
BadRefInv == BadAbs!Inv
ChainSpec == Ch!CSpec
ChainInv == Ch!CInv
ChainLive == Ch!CLive
ParamAct == [][P(x, doneExpr)!Next]_<<x, doneExpr>>
ParamInv == P(x, doneExpr)!Inv
====
