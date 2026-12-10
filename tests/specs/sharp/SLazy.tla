---- MODULE SLazy ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
Ign(a) == TRUE
Use(a) == a = 0
L1 ==
  ~(FALSE /\ (1 \div Z = 0))
L2 ==
  TRUE \/ (1 \div Z = 0)
L3 ==
  FALSE => (1 \div Z = 0)
L4 ==
  IF TRUE THEN TRUE ELSE (1 \div Z = 0)
L5 ==
  IF FALSE THEN (1 \div Z = 0) ELSE TRUE
L6 ==
  CASE TRUE -> TRUE [] FALSE -> (1 \div Z = 0)
L7 ==
  CASE FALSE -> (1 \div Z = 0) [] TRUE -> TRUE
L8 ==
  CASE TRUE -> TRUE [] (1 \div Z = 0) -> FALSE
L9 ==
  CASE FALSE -> FALSE [] OTHER -> TRUE
L10 ==
  \E y \in {1, 2} : y = 1 \/ (1 \div (y - 2 + Z) = 0)
L11 ==
  \A y \in {2, 1} : (y = 2 /\ (1 \div (y - 1 + Z) = 1)) \/ y = 1
L12 ==
  ~\A y \in {1, 2} : y # 1 /\ (1 \div (y - 1 + Z) = 0)
L13 ==
  (CHOOSE y \in {1, 2} : y = 1 \/ (1 \div (y - 1 + Z) = 0)) = 1
L14 ==
  [y \in {1, 2} |-> 1 \div (y - 2 + Z)][1] = -1
L15 ==
  LET a == 1 \div Z IN TRUE
L16 ==
  Ign(1 \div Z)
L17 ==
  /\ FALSE => (1 \div Z = 0)
  /\ TRUE
L18 ==
  \/ TRUE
  \/ (1 \div Z = 0)
L19 ==
  ~\E y \in {} : (1 \div Z = 0)
L20 ==
  \A y \in {} : (1 \div Z = 0)
L21 ==
  [[y \in {1, 2} |-> 1 \div (y - 2 + Z)] EXCEPT ![1] = 5][1] = 5
L22 ==
  DOMAIN [y \in {1, 2} |-> 1 \div (y - 2 + Z)] = {1, 2}
L23 ==
  LET f[n \in 0 .. 3] == IF n = 0 THEN 0 ELSE f[n - 1] + 1 IN f[2] = 2
L24 ==
  TRUE \/ 1
L25 ==
  ~(FALSE /\ 1)
L26 ==
  FALSE => 1
L27 ==
  \E y \in {1, 2} : y = 1 \/ y
L28 ==
  (IF TRUE THEN 1 ELSE (1 \div Z = 0)) = 1
L29 ==
  Len(<<1, 1 \div (Z + 1)>>) = 2
L30 ==
  [a |-> 1, b |-> 1 \div (Z + 1)].a = 1
L31 ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)] IN f[1] = -1
E_and == TRUE /\ (1 \div Z = 0)
E_or == FALSE \/ (1 \div Z = 0)
E_imp == TRUE => (1 \div Z = 0)
E_equiv == FALSE <=> (1 \div Z = 0)
E_ite == IF FALSE THEN TRUE ELSE (1 \div Z = 0)
E_case == CASE FALSE -> TRUE [] TRUE -> (1 \div Z = 0)
E_casenone == CASE x = 5 -> TRUE [] x = 6 -> FALSE
E_caseguard == CASE FALSE -> TRUE [] (1 \div Z = 0) -> TRUE
E_exists == \E y \in {1, 2} : y = 2 /\ (1 \div (y - 1 - 1 + Z) = 0)
E_forall == \A y \in {1, 2} : y = 1 \/ (1 \div (y - 2 + Z) = 0)
E_filter == {y \in {1, 2} : y = 1 \/ (1 \div (y - 2 + Z) = 0)} # {}
E_map == {1 \div (y - 2 + Z) : y \in {1, 2}} # {}
E_fcneq == [y \in {1, 2} |-> 1 \div (y - 2 + Z)] = [y \in {1, 2} |-> 0]
E_fcnapp2 == [y \in {1, 2} |-> 1 \div (y - 2 + Z)][2] = 0
E_letuse == LET a == 1 \div Z IN a = 0
E_arguse == Use(1 \div Z)
E_choose == (CHOOSE y \in {1, 2} : y = 2 /\ (1 \div (y - 2 + Z) = 0)) = 1
E_andnb == TRUE /\ (1 + Z)
E_andnb1 == (1 + Z) /\ TRUE
E_ornb == FALSE \/ (1 + Z)
E_notnb == ~(1 + Z)
E_impnb == (1 + Z) => TRUE
E_itenb == IF 1 + Z THEN TRUE ELSE FALSE
E_existsnb == \E y \in {1, 2} : y + Z
E_forallnb == \A y \in {1, 2} : y + Z
E_filternb == {y \in {1, 2} : y + Z} = {}
E_casenb == CASE 1 + Z -> TRUE [] OTHER -> FALSE
E_invnb == x + 1
E_equivnb == TRUE <=> (1 + Z)
E_seqelem == Len(<<1, 1 \div Z>>) = 2
E_recfld == [a |-> 1, b |-> 1 \div Z].a = 1
E_setelem == {1, 1 \div Z} # {}
NextL == \/ FALSE /\ x' = 1 \div Z
         \/ x' = 1 - x
NextE == \/ x = 0 /\ x' = 1
         \/ x = 1 /\ x' = 1 \div Z
NextIf == x' = IF x = 0 THEN 1 ELSE 1 \div Z
NextCase == x' = CASE x = 0 -> 1 [] x = 2 -> 0
NextCaseA == CASE x = 0 -> x' = 1 [] x = 2 -> x' = 0
NextEx == \E y \in {0, 1} : (y = 1 /\ x' = y) \/ x' = 1 \div Z
NextFilt == x' \in {y \in {0, 1} : y = 1 \/ 1 \div Z = 0}
NextNb == x' = 1 - x /\ (1 + x)
InitE == x = 1 \div (x - x)
InitE2 == x \in {0, 1} /\ x = 1 \div (x - x)
InitL == x \in {0, 1} /\ (x = 1 \/ 1 \div x = 0)
FL == [y \in {1, 2} |-> 1 \div (y - 2 + Z)]
L32 ==
  [[y \in {1, 2} |-> 1 \div (y - 2 + Z)] EXCEPT ![3] = 5][1] = -1
L33 ==
  [[y \in {1, 2} |-> 1 \div (y - 2 + Z)] EXCEPT ![1] = @ + 1][1] = 0
L34 ==
  FL[1] = -1
L35 ==
  [[y \in {1, 2} |-> 1 \div (y - 2 + Z)] EXCEPT ![1] = 7, ![1] = @ * 2][1] = 14
L36 ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)] IN f[1] = -1 \/ f = FL
L37 ==
  LET f == [y \in {1, 2} |-> 1 \div (y - 2 + Z)] IN f[1] = -1 /\ DOMAIN f = {1, 2}
E_fcnexcsel == [[y \in {1, 2} |-> 1 \div (y - 2 + Z)] EXCEPT ![2] = 5][1] = -1
E_fcnout == [y \in {1, 2} |-> 1 \div (y - 2 + Z)][3] = 0
E_fcnexcdef == [FL EXCEPT ![1] = 3][2] = 0
====
