---- MODULE SAny ----
EXTENDS Integers, FiniteSets, TLC
CONSTANT mv
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Z == x - x
Ok == /\ (1 + Z) \in Any
      /\ "a" \in Any
      /\ {1 + Z} \in Any
      /\ TRUE \in Any
      /\ Any \in Any
      /\ ~IsFiniteSet(Any)
      /\ ToString(Any) = "ANY"
      /\ (1 + Z) \in (Any \cup {2})
      /\ (1 + Z) \in (Any \cap {1, 2})
      /\ ~((1 + Z) \in ({1} \ Any))
      /\ ~((1 + Z) \in (Any \ {1}))
      /\ {1 + Z} \subseteq Any
      /\ {1 + Z} \in SUBSET Any
      /\ (1 + Z) \in TLCEval(Any)
      /\ Any # mv
      /\ mv # Any
E_eqint == Any = 1 + Z
E_eqnat == Any = Nat
E_card == Cardinality(Any) = Z
E_enum == \E y \in Any : y = Z
E_sub == Any \subseteq {1 + Z}
====
