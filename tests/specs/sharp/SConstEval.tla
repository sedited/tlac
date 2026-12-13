---- MODULE SConstEval ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT MX
VARIABLE x
Bad == {0, "a", MX}
UnusedErr == 1 \div 0
Init == x = 0
Next == x' = 1 - x
NextDefer == x' = IF x = 0 THEN 1 ELSE (1 \div 0)
InvDeferOk ==
  /\ x >= 0
  /\ (IF FALSE THEN (1 \div 0) ELSE 0) = 0
  /\ (IF FALSE THEN (CHOOSE v \in {0, "a"} : TRUE) ELSE 0) = 0
  /\ (IF FALSE THEN Any = Any ELSE TRUE)
  /\ (IF FALSE THEN ToString({0, "a"}) ELSE "ok") = "ok"
  /\ (IF FALSE THEN PrintT(1 \div 0) ELSE TRUE)
  /\ ~(FALSE /\ (1 \div 0 = 0))
  /\ (TRUE \/ ([y \in {1} |-> y][2] = 0))
  /\ (CASE TRUE -> TRUE [] FALSE -> (1 \div 0 = 0))
  /\ (IF FALSE THEN 1 \in Bad ELSE TRUE)
InvDeferDiv0 == x >= 0 /\ (IF TRUE THEN (1 \div 0) ELSE 0) = 0
InvDeferBad == x >= 0 /\ 1 \in Bad
InvDeferTStr == x >= 0 /\ ToString({0, "a"}) = ""
InvDeferPrint == x >= 0 /\ PrintT({0, "a"})
InvDeferAny == x >= 0 /\ (IF TRUE THEN Any = Any ELSE TRUE)
InitCaseErr == x = (CASE FALSE -> 1)
InvNarrowOk ==
  /\ x >= 0
  /\ ToString(1..100000) = "1..100000"
  /\ ToString([i \in 1..3 |-> i * 2]) = "<<2, 4, 6>>"
  /\ ToString(Any) = "ANY"
  /\ PrintT(1..3)
  /\ Print("tag", 1..2) = 1..2
  /\ ToString(Print("p", 1)) = "1"
  /\ Any \in Any
  /\ ~IsFiniteSet(Any)
  /\ <<Any, 1>>[2] = 1
  /\ [a |-> Any].a \in Any
BigRange == 1..5000
BigFilter == {i \in 1..2000 : i % 2 = 0}
BigMap == {i * 2 : i \in 1..2000}
BigFcn == [i \in 1..2000 |-> i + 1]
BigSub == SUBSET (1..14)
InvBigOk ==
  /\ x >= 0
  /\ 4 \in BigFilter
  /\ 8 \in BigMap
  /\ BigFcn[1000] = 1001
  /\ {1, 2} \in BigSub
  /\ Cardinality(BigRange) = 5000
====
