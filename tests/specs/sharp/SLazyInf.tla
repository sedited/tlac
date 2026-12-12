---- MODULE SLazyInf ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 4
PSet == \A P \in {{n \in Nat : n % 2 = 0}} :
          []((x % 2 = 0) <=> (x \in P))
PTup == \A P \in {{<<a, b>> \in Nat \X Nat : a + b < 10}} :
          [](<<x, x>> \in P)
PFcn == \A F \in {[n \in Nat |-> n * 2 + 1]} :
          [](F[x] = x * 2 + 1 /\ x \in DOMAIN F)
PFcnTup == \A F \in {[<<a, b>> \in Nat \X Nat |-> a + b]} :
             [](F[<<x, 1>>] = x + 1 /\ <<x, 1>> \in DOMAIN F)
PFcnMulti == \A F \in {[a \in Nat, b \in Int |-> a - b]} :
               [](F[<<x, -1>>] = x + 1 /\ <<x, -1>> \in DOMAIN F)
PDirect == [](((x + 1) \in {n \in Nat : n > 0}) /\ ~(0 \in {n \in Nat : n > 0}))
POod == \A F \in {[n \in Nat |-> n + 1]} :
          [](F[x - 1] = 0)
====
