---- MODULE SInstAbs ----
EXTENDS Integers
VARIABLES a, done
vars == <<a, done>>
Init == a = 0 /\ done = FALSE
Step == a < 2 /\ a' = a + 1 /\ done' = FALSE
Finish == a = 2 /\ ~done /\ done' = TRUE /\ UNCHANGED a
Next == Step \/ Finish
Fair == WF_vars(Finish)
Spec == Init /\ [][Next]_vars /\ Fair
Inv == done => a = 2
Live == (a = 2) ~> done
====
