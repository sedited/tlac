---- MODULE SInstChain ----
EXTENDS Integers
VARIABLES u, d
Inner == INSTANCE SInstAbs WITH a <- u, done <- d
CSpec == Inner!Spec
CInv == Inner!Inv
CLive == Inner!Live
====
