---- MODULE SLazyFcn ----
EXTENDS Naturals, Integers, Sequences
VARIABLE x

Z == x - x
Init == x = 0
Next == x' = 1 - x

F(a) == [y \in {1, 2} |-> 1 \div (y - 2 + a)]
C == [y \in {1, 2} |-> 1 \div (y - 2)]
FN == [y \in Nat |-> y + 1]

OpApp(u) == u[1]
OpDom(u) == DOMAIN u
OpAppDom(u) == u[1] = -1 /\ DOMAIN u = {1, 2}
OpId(u) == u

RECURSIVE RecOp(_)
RecOp(n) == IF n = 0 THEN F(Z) ELSE RecOp(n - 1)

RecFcn[n \in 0..1] == IF n = 0 THEN F(Z) ELSE RecFcn[n - 1]

I == INSTANCE SLazyFcnInst WITH G <- F(Z)

FKL == [y \in 1..2 |-> [z \in {1} |-> 1 \div (y - 2 + Z)]]

Inv1 ==
  /\ F(Z)[1] = -1
  /\ OpId(F(Z))[1] = -1
  /\ LET f == F(Z) IN f[1] = -1 /\ DOMAIN f = {1, 2}

Inv2 ==
  /\ OpApp(F(Z)) = -1
  /\ OpAppDom(F(Z))
  /\ LET f == F(Z) IN OpApp(f) = -1 /\ OpDom(f) = {1, 2}

Inv3 ==
  /\ <<F(Z)>>[1][1] = -1
  /\ [a |-> F(Z)].a[1] = -1
  /\ [z \in {1} |-> F(Z)][1][1] = -1
  /\ LET f == F(Z) IN <<f>>[1][1] = -1 /\ [a |-> f].a[1] = -1 /\ DOMAIN f = {1, 2}

Inv4 ==
  /\ RecOp(2)[1] = -1
  /\ RecFcn[1][1] = -1
  /\ LET f == RecOp(1) IN f[1] = -1 /\ DOMAIN f = {1, 2}
  /\ LET f == RecFcn[1] IN f[1] = -1 /\ DOMAIN f = {1, 2}

Inv5 ==
  /\ I!Get[1] = -1
  /\ I!Make(Z)[1] = -1
  /\ LET f == I!Get IN f[1] = -1 /\ DOMAIN f = {1, 2}
  /\ LET f == I!Make(Z) IN f[1] = -1 /\ DOMAIN f = {1, 2}

Inv6 ==
  /\ C[1] = -1
  /\ FN[5] = 6
  /\ DOMAIN FN = Nat
  /\ [FN EXCEPT ![5] = 99][5] = 99
  /\ [FN EXCEPT ![5] = 99][4] = 5

Inv7 ==
  /\ (LET f == F(Z) IN [z \in {1} |-> IF f[1] = -1 /\ DOMAIN f = {1, 2} THEN 1 ELSE 0])[1] = 1
  /\ (LET f == FKL IN f[1][1] < 5 /\ Len(f) = 2)
  /\ (LET f == FKL IN f[1][1] = -1 /\ DOMAIN f = {1, 2} /\ f[1][1] = -1)

ErrKLFail ==
  LET f == FKL IN Len(f) = 2

ErrCForce ==
  C = C

ErrLowerDom ==
  (LET f == F(Z) IN [z \in {1} |-> IF DOMAIN f = {1, 2} THEN 1 ELSE 0])[1] = 1

ErrDomF ==
  DOMAIN F(Z) = {1, 2}

ErrDomApp ==
  LET f == F(Z) IN f[1] = -1 /\ f = f
====
