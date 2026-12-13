---- MODULE SConstImpure ----
EXTENDS Integers, TLC
CONSTANT F(_), R(_), T, P(_)
VARIABLE x
Apply(G(_), a) == G(a)
Id(a) == a
M1 == INSTANCE SConstImpureSub WITH F <- RandomElement, C <- 0
M2 == INSTANCE SConstImpureSub WITH F <- PrintT, C <- JavaTime
Init == x = 0
Next == x' = x
InvArgTlc == x >= 0 /\ Apply(TLCGet, "level") = 1
InvCfgTlc == x >= 0 /\ F("level") = 1
InvArgRand == x >= 0 /\ ToString(Apply(RandomElement, {1, 2})) \in {"1", "2"}
InvCfgRand == x >= 0 /\ ToString(R({1, 2})) \in {"1", "2"}
InvCfgTime == x >= 0 /\ ToString(T) # ""
InvArgPrint == x >= 0 /\ ToString(Apply(PrintT, "arg")) = "TRUE"
InvCfgPrint == x >= 0 /\ ToString(P("cfg")) = "TRUE"
InvInstRand == x >= 0 /\ M1!SRand
InvInstTime == x >= 0 /\ M2!STime
InvPrintOk == x >= 0 /\ Apply(PrintT, "ok_arg") /\ P("ok_cfg")
====
