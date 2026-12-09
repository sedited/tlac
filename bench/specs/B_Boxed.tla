---- MODULE B_Boxed ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS P
VARIABLES net, log, bal, seq

Init ==
  /\ net = {}
  /\ log = <<>>
  /\ bal = [p \in P |-> 300]
  /\ seq = 0

Send(p, q) ==
  /\ p /= q
  /\ seq < 6
  /\ Cardinality(net) < 5
  /\ bal[p] >= 100
  /\ LET m == [src |-> p, dst |-> q, amt |-> 100, id |-> seq, kind |-> "pay"]
     IN /\ m \notin net
        /\ net' = net \cup {m}
        /\ bal' = [bal EXCEPT ![p] = @ - 100]
        /\ seq' = seq + 1
        /\ UNCHANGED log

Deliver ==
  \E m \in net :
    /\ net' = net \ {m}
    /\ bal' = [bal EXCEPT ![m.dst] = @ + m.amt]
    /\ log' = IF Len(log) < 4
              THEN Append(log, [who |-> m.dst, id |-> m.id, amt |-> m.amt])
              ELSE Tail(Append(log, [who |-> m.dst, id |-> m.id, amt |-> m.amt]))
    /\ UNCHANGED seq

Next ==
  \/ \E p, q \in P : Send(p, q)
  \/ Deliver

RECURSIVE SumNet(_)
SumNet(ms) ==
  IF ms = {} THEN 0
  ELSE LET m == CHOOSE x \in ms : TRUE
       IN m.amt + SumNet(ms \ {m})

SumBal ==
  bal["a"] + bal["b"] + bal["c"]

Inv ==
  /\ Len(log) <= 4
  /\ Cardinality(net) <= 5
  /\ SumBal + SumNet(net) = 900
====
