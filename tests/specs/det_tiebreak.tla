---- MODULE det_tiebreak ----
EXTENDS Naturals, TLC
VARIABLES branch, step, tag, label
vars == <<branch, step, tag, label>>

Init == branch = 0 /\ step = 0 /\ tag = 0 /\ label = {}

NextInv ==
  \/ (branch = 0 /\ step = 0 /\
      ((branch' = 1 /\ step' = 1 /\ tag' = 0 /\ label' = {"b0"}) \/
       (\E t \in 1..1000 : branch' = 2 /\ step' = 1 /\ tag' = t /\ label' = {ToString(t)})))
  \/ (branch = 1 /\ step = 1 /\ branch' = 1 /\ step' = 2 /\ tag' = tag /\ label' = label)
  \/ (branch = 2 /\ step = 1 /\ branch' = 2 /\ step' = 2 /\ tag' = tag /\ label' = label)
  \/ (step = 2 /\ UNCHANGED vars)

InitTie ==
  \/ (branch = 1 /\ step = 2 /\ tag = 0 /\ label = {"b0"})
  \/ (\E t \in 1..500 : branch = 2 /\ step = 2 /\ tag = t /\ label = {ToString(t)})

NextStay == UNCHANGED vars

NextDead ==
  branch = 0 /\ step = 0 /\ \E t \in 1..128 : branch' = 1 /\ step' = 1 /\ tag' = t /\ label' = {ToString(t)}

NextInvVsDead ==
  \/ (branch = 0 /\ step = 0 /\
      ((\E t \in 1..128 : branch' = 1 /\ step' = 1 /\ tag' = t /\ label' = {ToString(t)}) \/
       (\E t \in 999..1000 : branch' = 2 /\ step' = 1 /\ tag' = t /\ label' = {ToString(t)})))
  \/ (branch = 2 /\ step = 1 /\ branch' = 2 /\ step' = 2 /\ tag' = tag /\ label' = label)

InvA == ~(branch = 2 /\ step = 2 /\ tag \in {499, 500, 999, 1000})
InvB == ~(branch = 1 /\ step = 2)

ActA == [][~(branch' = 2 /\ step' = 2 /\ tag' \in {999, 1000})]_vars
ActB == [][~(branch' = 1 /\ step' = 2)]_vars
====
