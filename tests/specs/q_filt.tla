---- MODULE q_filt ----
EXTENDS Naturals
VARIABLE x
P(y) == IF y = 1 THEN TRUE ELSE y = "a"
Flt(S) == {y \in S : P(y)}
Init == x = 0
Next == x < 1 /\ x' = x + 1
NotEmpty == {y \in {1, 2 + x} : P(y)} # {}
Ex == \E z \in {y \in {1, 2 + x} : P(y)} : TRUE
OpEx == \E z \in Flt({1, 2 + x}) : TRUE
OpNotEmpty == Flt({1, 2 + x}) # {}
ChooseT == (CHOOSE z \in {y \in {1, 2 + x} : P(y)} : TRUE) = 1
ChooseQ == (CHOOSE z \in {y \in {1, 2 + x} : P(y)} : z = 1) = 1
ActNext == x = 0 /\ \E z \in {y \in {1, 2 + x} : P(y)} : x' = z
ActInv == x # 1
Live == <>(x = 1)
LetFilt == LET big == (\E z \in {y \in {1, 2 + x} : P(y)} : z < 5) \/ x < 3 IN big /\ big
LetAtom == LET big == (\E z \in {y \in {1, 3 + x} : y > 0} : z > 5 /\ z # 7) \/ ~(1 + x \in {"a", "b"}) IN big /\ big
====
