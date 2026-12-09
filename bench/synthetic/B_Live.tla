---- MODULE B_Live ----
EXTENDS Naturals, FiniteSets
CONSTANTS N
VARIABLES pc, tok, done

Procs == 1..N
vars == <<pc, tok, done>>

TypeOK ==
  /\ pc \in [Procs -> {"idle", "want", "wait", "crit"}]
  /\ tok \in Procs
  /\ done \in [Procs -> 0..2]

Init ==
  /\ pc = [p \in Procs |-> "idle"]
  /\ tok = 1
  /\ done = [p \in Procs |-> 0]

Want(p) ==
  /\ pc[p] = "idle"
  /\ done[p] < 2
  /\ pc' = [pc EXCEPT ![p] = "want"]
  /\ UNCHANGED <<tok, done>>

Queue(p) ==
  /\ pc[p] = "want"
  /\ pc' = [pc EXCEPT ![p] = "wait"]
  /\ UNCHANGED <<tok, done>>

Enter(p) ==
  /\ pc[p] = "wait"
  /\ tok = p
  /\ pc' = [pc EXCEPT ![p] = "crit"]
  /\ UNCHANGED <<tok, done>>

Exit(p) ==
  /\ pc[p] = "crit"
  /\ pc' = [pc EXCEPT ![p] = "idle"]
  /\ done' = [done EXCEPT ![p] = @ + 1]
  /\ tok' = IF p = N THEN 1 ELSE p + 1

Pass(p) ==
  /\ tok = p
  /\ pc[p] \in {"idle", "want"}
  /\ tok' = IF p = N THEN 1 ELSE p + 1
  /\ UNCHANGED <<pc, done>>

Next ==
  \E p \in Procs : Want(p) \/ Queue(p) \/ Enter(p) \/ Exit(p) \/ Pass(p)

Spec ==
  /\ Init
  /\ [][Next]_vars
  /\ \A p \in Procs : WF_vars(Queue(p)) /\ WF_vars(Enter(p)) /\ WF_vars(Exit(p)) /\ WF_vars(Pass(p))

MutualExclusion ==
  \A p, q \in Procs : (pc[p] = "crit" /\ pc[q] = "crit") => p = q

NoStarve ==
  \A p \in Procs : (pc[p] = "wait") ~> (pc[p] = "crit")
====
