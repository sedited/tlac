---- MODULE s_inst_const_inner ----
EXTENDS Naturals, FiniteSets
CONSTANTS Peers, Hashes
VARIABLE st

Keys == Peers \X Hashes

Inv ==
  /\ \A p \in Peers : p \in {1, 2, 3}
  /\ \E p \in Peers : p = 3
  /\ \A h \in Hashes : h[2] = 1 /\ h \in {<<1, 1>>, <<2, 1>>}
  /\ {h \in Hashes : h = <<1, 1>>} = {<<1, 1>>}
  /\ {k \in Keys : k[1] = 3 /\ k[2] = <<2, 1>>} = {<<3, <<2, 1>>>>}
  /\ \A k \in Keys : st[k] \in 0..1
  /\ Cardinality({p \in Peers : p >= 2}) = 2
====
