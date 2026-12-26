---- MODULE SInvcOv ----
EXTENDS Integers
CONSTANT C(_)
VARIABLES x, y, z, w, a, b, c, d

Apply(Op(_), v) == Op(v)
F(v) == v = 0
G(v) == x = v
H(v) == v = 0

Init == x = 0 /\ y = 0 /\ z = 0 /\ w = 0 /\ a = 0 /\ b = 0 /\ c = 0 /\ d = 0
Next == x' = 1 /\ UNCHANGED <<y, z, w, a, b, c, d>>

InvOpArg == Apply(F, 0) /\ y = 0 /\ z = 0 /\ w = 0 /\ a = 0 /\ b = 0 /\ c = 0 /\ d = 0
InvConst == C(0) /\ y = 0 /\ z = 0 /\ w = 0 /\ a = 0 /\ b = 0 /\ c = 0 /\ d = 0
====
