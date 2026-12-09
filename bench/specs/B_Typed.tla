---- MODULE B_Typed ----
EXTENDS Naturals, FiniteSets
CONSTANTS P
VARIABLES st, cnt, acks, epoch

TypeOK ==
  /\ st \in [P -> {"idle", "prep", "commit", "abort"}]
  /\ cnt \in [P -> 0..4]
  /\ acks \subseteq P
  /\ epoch \in 0..5

Init ==
  /\ st = [p \in P |-> "idle"]
  /\ cnt = [p \in P |-> 0]
  /\ acks = {}
  /\ epoch = 0

Prep(p) ==
  /\ st[p] = "idle"
  /\ cnt[p] < 4
  /\ st' = [st EXCEPT ![p] = "prep"]
  /\ cnt' = [cnt EXCEPT ![p] = @ + 1]
  /\ acks' = acks \cup {p}
  /\ UNCHANGED epoch

Commit(p) ==
  /\ st[p] = "prep"
  /\ p \in acks
  /\ st' = [st EXCEPT ![p] = "commit"]
  /\ UNCHANGED <<cnt, acks, epoch>>

Abort(p) ==
  /\ st[p] = "prep"
  /\ st' = [st EXCEPT ![p] = "abort"]
  /\ acks' = acks \ {p}
  /\ UNCHANGED <<cnt, epoch>>

Reset(p) ==
  /\ st[p] \in {"commit", "abort"}
  /\ st' = [st EXCEPT ![p] = "idle"]
  /\ acks' = acks \ {p}
  /\ UNCHANGED <<cnt, epoch>>

NextEpoch ==
  /\ epoch < 5
  /\ \A p \in P : st[p] \in {"idle", "commit"}
  /\ epoch' = epoch + 1
  /\ st' = [p \in P |-> "idle"]
  /\ acks' = {}
  /\ UNCHANGED cnt

Next ==
  \/ \E p \in P : Prep(p) \/ Commit(p) \/ Abort(p) \/ Reset(p)
  \/ NextEpoch

Inv ==
  /\ Cardinality(acks) <= Cardinality(P)
  /\ \A p \in P : st[p] = "commit" => p \in acks
====
