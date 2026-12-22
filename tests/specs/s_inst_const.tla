---- MODULE s_inst_const ----
EXTENDS Naturals
CONSTANTS Peers, Hashes
VARIABLES x, m
vars == <<x, m>>

CPeers == {1, 2, 3}
CHashes == {<<1, 1>>, <<2, 1>>}
CKeys == CPeers \X CHashes

Inner == INSTANCE s_inst_const_inner WITH Peers <- CPeers, Hashes <- CHashes, st <- m

Init ==
  /\ x \in Peers
  /\ m = [k \in CKeys |-> 0]

Next ==
  /\ x' \in Peers
  /\ \E k \in CKeys : m' = [m EXCEPT ![k] = 1 - @]

TypeOK ==
  /\ x \in Peers
  /\ \A h \in Hashes : h \in 1..2

Inv ==
  /\ TypeOK
  /\ Inner!Inv
====
