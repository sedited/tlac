---- MODULE SLazyDom2 ----
EXTENDS Naturals, Integers, FiniteSets
VARIABLE x

Z == x - x
Init == x = 0
Next == x' = 1 - x

OpDom(g) == DOMAIN g = {1, 2}
OpApp(g) == g[1]
HO(Q(_), g) == Q(g)

Next9178 ==
  (\A <<u, v>> \in {<<0, 0>>} :
     LET f == [[y \in {1, 2} |-> 1 \div (y - 2 + Z)] EXCEPT ![1] = 5]
     IN f[1] = 5 /\ DOMAIN f = {1, 2}) /\ FALSE

A1_9250 == x' = 1 - x
A2_9250 ==
  IF (LET f == [y \in {1, 2} |-> IF y = 1 THEN -1 ELSE <<0>>[2]]
      IN f[1] = -1 /\ 2 \in DOMAIN f)
  THEN x' = 1 - x
  ELSE x' = x
Next9250 == A1_9250 \/ A2_9250
Spec9250 == Init /\ [][Next9250]_x /\ WF_x(Next9250)
Prop9250 == []<>(x = 0)

InitFa ==
  (\A v \in {1} :
     LET f == [y \in {1, 2} |-> 1 \div (y - 2)]
     IN f[1] = -1 /\ DOMAIN f = {1, 2}) /\ x = 0

NextActImp ==
  (LET P == (LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
             IN f[1] = -1 /\ DOMAIN f = {1, 2})
   IN (TRUE => P)) /\ x' = 1 - x

InvCapture ==
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
         Op(u) == f[u]
     IN Op(1) = -1 /\ DOMAIN f = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
         Op(u) == u \in DOMAIN f
     IN f[1] = -1 /\ Op(2)
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
         Op(u) == f[u] = -1 /\ DOMAIN f = {1, 2}
     IN Op(1)

InvOpIte ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN OpDom(IF f[1] = -1 THEN f ELSE [y \in {1} |-> 0])

InvHO ==
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] = -1 /\ HO(OpDom, f)
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN HO(OpApp, f) = -1 /\ DOMAIN f = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] = -1 /\ HO(LAMBDA u : DOMAIN u = {1, 2}, f)

InvBranchApp ==
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN (IF TRUE THEN f ELSE [y \in {1} |-> 0])[1] = -1 /\ DOMAIN f = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN (CASE TRUE -> f [] OTHER -> [y \in {1} |-> 0])[1] = -1 /\ DOMAIN f = {1, 2}
  /\ LET g == IF TRUE THEN [y \in {1, 2} |-> 1 \div (y - 2 + Z)] ELSE [y \in {1} |-> 0]
     IN g[1] = -1 /\ DOMAIN g = {1, 2}
  /\ LET g == CASE TRUE -> [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN g[1] = -1 /\ DOMAIN g = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
         g == IF TRUE THEN f ELSE [y \in {1} |-> 0]
     IN g[1] = -1 /\ DOMAIN g = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] = -1 /\ DOMAIN (LET k == 1 IN IF k = 1 THEN f ELSE [y \in {1} |-> 0]) = {1, 2}

InvTransSeq ==
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
         h == DOMAIN f
         k == h
     IN f[1] + Cardinality(k) = 1
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
         Op(u) == DOMAIN u
         h == Op(f)
         k == h
     IN f[1] + Cardinality(k) = 1
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN f[1] + 2 \in DOMAIN f

InvDeep ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
  IN (((((((((((((((f[1] = -1 /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ TRUE) /\ DOMAIN f = {1, 2}

InvExcNest ==
  /\ LET f == [y \in {1, 2} |-> IF y = 1 THEN <<10, 20>> ELSE 1 \div (y - 2 + Z)]
     IN f[1][1] = 10 /\ DOMAIN [f EXCEPT ![1][2] = 99] = {1, 2}
  /\ LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
     IN ([y \in {1} |-> f][1])[1] = -1 /\ DOMAIN f = {1, 2}

NextAssign ==
  x' = (LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
        IN f[1] + Cardinality(DOMAIN f))
====
