---- MODULE B_SymBoxed ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS P
VARIABLES net, state, round

Init ==
  /\ net = {}
  /\ state = [p \in P |-> "init"]
  /\ round = [p \in P |-> 0]

Propose(p) ==
  /\ state[p] = "init"
  /\ round[p] < 2
  /\ Cardinality(net) < 5
  /\ LET m == [type |-> "prop", from |-> p, r |-> round[p]]
     IN /\ m \notin net
        /\ net' = net \cup {m}
        /\ state' = [state EXCEPT ![p] = "voted"]
        /\ UNCHANGED round

Vote(p) ==
  \E m \in net :
    /\ m.type = "prop"
    /\ m.from /= p
    /\ Cardinality(net) < 5
    /\ LET v == [type |-> "vote", from |-> p, to |-> m.from, r |-> m.r]
       IN /\ v \notin net
          /\ net' = net \cup {v}
          /\ UNCHANGED <<state, round>>

Drop ==
  \E m \in net :
    /\ net' = net \ {m}
    /\ UNCHANGED <<state, round>>

Advance(p) ==
  /\ state[p] = "voted"
  /\ round[p] < 2
  /\ \E m \in net : m.type = "vote" /\ m.to = p /\ m.r = round[p]
  /\ round' = [round EXCEPT ![p] = @ + 1]
  /\ state' = [state EXCEPT ![p] = "init"]
  /\ UNCHANGED net

Next ==
  \/ \E p \in P : Propose(p) \/ Vote(p) \/ Advance(p)
  \/ Drop

Perms == Permutations(P)

Inv ==
  /\ Cardinality(net) <= 5
  /\ \A p \in P : round[p] <= 2
====
