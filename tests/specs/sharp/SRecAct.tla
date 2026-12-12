---- MODULE SRecAct ----
EXTENDS Integers
VARIABLES x, y
RECURSIVE InitRec(_, _)
InitRec(v, n) == IF n = 0 THEN v = 0 ELSE InitRec(v, n - 1)
Init == InitRec(x, 2) /\ InitRec(y, 1)
RECURSIVE StepX(_)
StepX(n) == IF n = 0 THEN x' = 0 ELSE (x' = n \/ StepX(n - 1))
RECURSIVE DecY(_)
DecY(n) == IF n = 0 THEN y' = 0 ELSE (DecY(n - 1) /\ y' = 0)
Next ==
  \/ (StepX(x + 1) /\ x < 3 /\ y' = y)
  \/ (x = 3 /\ DecY(2) /\ x' = 0)
  \/ LET RECURSIVE Bump(_)
         Bump(k) == IF k = 0 THEN y' = 1 ELSE Bump(k - 1)
     IN y = 0 /\ Bump(2) /\ x' = x
InvOk == x \in 0..3 /\ y \in 0..1
InvBad == ~(x = 3 /\ y = 1)
====
