---- MODULE SInitAggForall ----
EXTENDS Naturals
VARIABLES a, b, z

D == 1..2
R == 0..5

InitAll ==
  /\ a \in [D -> R]
  /\ b \in [D -> R]
  /\ z \in {0, 1}
  /\ \A i \in D : a[i] + b[i] <= 9 /\ z >= 0

InitPart ==
  /\ a \in [D -> R]
  /\ b \in [D -> R]
  /\ \A i \in D : a[i] + b[i] <= 9
  /\ z \in {0, 1}

InitDisj ==
  /\ (z = 0 \/ z = 1)
  /\ a \in [D -> R]
  /\ b \in [D -> R]
  /\ \A i \in D : a[i] + b[i] <= 9

Next ==
  \E i \in D :
    /\ a[i] > 0
    /\ a' = [a EXCEPT ![i] = @ - 1]
    /\ UNCHANGED <<b, z>>

Inv == \A i \in D : a[i] + b[i] <= 9
====
