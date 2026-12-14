---- MODULE SR2Fix ----
EXTENDS Naturals, Integers, TLC
VARIABLES x, y
vars == <<x, y>>

Init2 == x = 2 /\ y = 0
Init1 == x = 1 /\ y = 0
Init0 == x = 0 /\ y = 0

F == [n \in Nat |-> n]
G == [F EXCEPT ![1] = 1 \div 0]
NextExcVal == x' = G[x] /\ y' = y
NextExcAt == LET g == [[n \in Nat |-> n] EXCEPT ![0] = 1 \div @] IN x' = g[x] /\ y' = y
NextExcNest == LET g == [[n \in Nat |-> [a |-> n]] EXCEPT ![1].a = 1 \div (x - 2)] IN x' = g[x].a /\ y' = y
NextExcDom == x' = (IF 1 \in DOMAIN [[n \in Nat |-> n + x] EXCEPT ![1 \div (x - 1)] = 2] THEN 1 ELSE 2) /\ y' = y
NextExcPrint == x' = (IF 1 \in DOMAIN [[n \in Nat |-> n] EXCEPT ![Print("ek", 1)] = Print("ev", 2)] THEN 1 ELSE 2) /\ y' = y

BadAct == x = 1 /\ x' = 2 /\ y' = y
NextStay == x' = x /\ y' = y
SpecSfDiv0 == Init0 /\ [][NextStay]_vars /\ SF_(1 \div y)(BadAct)
PropSf == <>(x = 0)

RECURSIVE Loop(_)
Loop(n) == Loop(n + 1)
InitForallSo == (\A i \in {1} : x = Loop(0)) /\ y = 0

InitForallPrint == (\A i \in {1} : (x = 1 /\ PrintT("first")) \/ (x = 2 /\ PrintT("second"))) /\ y = 0
InvNot1 == x # 1
====
