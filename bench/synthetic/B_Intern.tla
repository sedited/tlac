---- MODULE B_Intern ----
EXTENDS Naturals, Sequences, FiniteSets
CONSTANTS Nodes, Txs
VARIABLES mempool, inflight, height, feeSum

Init ==
  /\ mempool = [n \in Nodes |-> {}]
  /\ inflight = [n \in Nodes |-> <<>>]
  /\ height = [n \in Nodes |-> 10000]
  /\ feeSum = 0

AddTx(n, t) ==
  /\ Cardinality(mempool[n]) < 3
  /\ ~\E r \in mempool[n] : r.tx = t
  /\ LET rec == [tx |-> t, fee |-> 1500 + t * 250, seen |-> height[n], owner |-> n]
     IN /\ mempool' = [mempool EXCEPT ![n] = @ \cup {rec}]
        /\ feeSum' = feeSum + rec.fee
        /\ UNCHANGED <<inflight, height>>

Relay(n, m) ==
  /\ n /= m
  /\ Len(inflight[m]) < 2
  /\ \E r \in mempool[n] :
       /\ ~\E q \in mempool[m] : q.tx = r.tx
       /\ inflight' = [inflight EXCEPT ![m] = Append(@, [from |-> n, tx |-> r.tx, fee |-> r.fee, seen |-> r.seen])]
       /\ UNCHANGED <<mempool, height, feeSum>>

Recv(n) ==
  /\ Len(inflight[n]) > 0
  /\ LET msg == Head(inflight[n])
         rec == [tx |-> msg.tx, fee |-> msg.fee, seen |-> msg.seen, owner |-> n]
     IN /\ inflight' = [inflight EXCEPT ![n] = Tail(@)]
        /\ IF Cardinality(mempool[n]) < 3 /\ ~\E r \in mempool[n] : r.tx = msg.tx
           THEN /\ mempool' = [mempool EXCEPT ![n] = @ \cup {rec}]
                /\ feeSum' = feeSum + rec.fee
           ELSE UNCHANGED <<mempool, feeSum>>
        /\ UNCHANGED height

Mine(n) ==
  /\ mempool[n] /= {}
  /\ height[n] < 10002
  /\ height' = [height EXCEPT ![n] = @ + 1]
  /\ LET dropped == CHOOSE r \in mempool[n] : TRUE
     IN /\ mempool' = [mempool EXCEPT ![n] = @ \ {dropped}]
        /\ feeSum' = feeSum - dropped.fee
  /\ UNCHANGED inflight

Next ==
  \E n \in Nodes :
    \/ \E t \in Txs : AddTx(n, t)
    \/ \E m \in Nodes : Relay(n, m)
    \/ Recv(n)
    \/ Mine(n)

NodeFees(n) ==
  LET S == mempool[n]
  IN IF S = {} THEN 0 ELSE (CHOOSE r \in S : TRUE).fee

Inv ==
  /\ feeSum >= 0
  /\ \A n \in Nodes : Len(inflight[n]) <= 2 /\ Cardinality(mempool[n]) <= 3 /\ NodeFees(n) >= 0
====
