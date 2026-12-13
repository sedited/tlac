---- MODULE SLazyDom ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x

OpDom(g) == DOMAIN g = {1, 2}
OpAppThenDom(g) == g[1] = -1 /\ DOMAIN g = {1, 2}
OpDomThenApp(g) == DOMAIN g = {1, 2} /\ g[1] = -1

G ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN f[1] = -1 /\ DOMAIN f = {1, 2}

InvOk ==
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] = -1 /\ DOMAIN f = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2)]
     IN f[1] = -1 /\ DOMAIN f = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] = -1 /\ DOMAIN [f EXCEPT ![1] = 5] = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] = -1 /\ DOMAIN [f EXCEPT ![3] = 5] = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN [f EXCEPT ![1] = 5][1] = 5 /\ DOMAIN f = {1, 2}
  /\ LET f == [[y \in {1, 2} |-> 1 \div (y - 2 + Z)] EXCEPT ![1] = 5]
     IN f[1] = 5 /\ DOMAIN f = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] = -1 /\ OpDom(f)
  /\ OpAppThenDom([y \in {1, 2} |-> 1 \div (y - 2 + Z)])
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
         g == f
     IN g[1] = -1 /\ DOMAIN f = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
         g == f
     IN f[1] = -1 /\ DOMAIN g = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] = -1 /\ (LET g == f IN DOMAIN g = {1, 2})
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN LET a == f[1] IN a = -1 /\ DOMAIN f = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN LET g == IF f[1] = -1 THEN f ELSE [y \in {1} |-> 0]
        IN DOMAIN g = {1, 2}
  /\ LET f == [y \in {1, 2}, z \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1, 1] = -1 /\ DOMAIN f = ({1, 2} \X {1, 2})
  /\ LET f == [<<y, z>> \in {<<1, 1>>, <<2, 2>>} |-> 1 \div (y - 2 + Z)]
     IN f[<<1, 1>>] = -1 /\ DOMAIN f = {<<1, 1>>, <<2, 2>>}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] = -1 /\ 2 \in DOMAIN f /\ (\E k \in DOMAIN f : k = 2) /\ Cardinality(DOMAIN f) = 2
  /\ LET f == [y \in Nat |-> 1 \div (y - 2 + Z)]
     IN 0 \in DOMAIN f

InvDomFirst ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN DOMAIN f = {1, 2} /\ f[1] = -1

InvDomOnly ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN DOMAIN f = {1, 2}

InvEq ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN f[1] = -1 /\ f = [y \in {1, 2} |-> 0]

InvExcErr ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN f[1] = -1 /\ DOMAIN [f EXCEPT ![2] = 5] = {1, 2}

InvBranch ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN (IF x = 0 THEN f[1] = -1 ELSE TRUE) /\ DOMAIN f = {1, 2}

InvDomErr ==
  LET f == [y \in {1 \div Z} |-> y]
  IN DOMAIN f = {}

InvOpDomFirst ==
  OpDomThenApp([y \in {1, 2} |-> 1 \div (y - 2 + Z)])

InvLetADFirst ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN LET a == f[1] IN DOMAIN f = {1, 2} /\ a = -1

InvEnabled ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN f[1] = -1 /\ ENABLED (DOMAIN f = {1, 2} /\ x' = 1 - x)

NextOk == x' = 1 - x /\ G

InitErr == x = 0 /\ G

InitOk ==
  x = 0 /\ (LET f == [y \in {1, 2} |-> 1 \div (y - 2)]
            IN f[1] = -1 /\ DOMAIN f = {1, 2})
====
