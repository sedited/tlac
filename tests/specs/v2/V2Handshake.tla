---------------------------- MODULE V2Handshake ----------------------------
EXTENDS Integers

CONSTANTS RT,
          G,
          MaxRst,
          V1RetryOn,
          RecvEmptyCheckOn,
          Mut

K == 8  T == 2  V == 3  H == 3  PFX == 2  VM == 16

VARIABLES att,
          gI, gR,
          sI, rR,
          sR, rI,
          rst,
          dgAt
vars == <<att, gI, gR, sI, rR, sR, rI, rst, dgAt>>

SendableI ==
    IF att = "v2" THEN K + gI + (IF rI >= K THEN T + V ELSE 0)
    ELSE VM
RespV2 == RT = "v2" /\ att = "v2" /\ rR >= 1
SendableR ==
    CASE RT = "v2" /\ att = "v2" -> IF rR >= 1 THEN K + gR + (IF rR >= K THEN T + V ELSE 0) ELSE 0
      [] RT = "v1first" -> VM
      [] OTHER -> 0
DoneI == rI >= K + gR + T + V
DoneR == rR >= K + gI + T + V
RespRejects == att = "v2" /\ (RT # "v2" \/ Mut = "rejectv2") /\ rR >= (IF Mut = "h2" THEN 2 ELSE H)
ShouldReconnectV1 == att = "v2" /\ (~RecvEmptyCheckOn \/ rI = 0) /\ sI >= H

Init ==
    /\ att = "v2" /\ gI \in 0..G /\ gR \in 0..G
    /\ sI = 0 /\ rR = 0 /\ sR = 0 /\ rI = 0 /\ rst = 0 /\ dgAt = -1

Live == att \in {"v2", "v1"}

SendI == /\ Live /\ sI < SendableI /\ sI' = sI + 1 /\ UNCHANGED <<att, gI, gR, rR, sR, rI, rst, dgAt>>
SendR == /\ Live /\ sR < SendableR /\ sR' = sR + 1 /\ UNCHANGED <<att, gI, gR, sI, rR, rI, rst, dgAt>>
RecvR == /\ Live /\ ~RespRejects /\ rR < sI /\ rR' = rR + 1 /\ UNCHANGED <<att, gI, gR, sI, sR, rI, rst, dgAt>>
RecvI == /\ Live /\ rI < sR /\ rI' = rI + 1 /\ UNCHANGED <<att, gI, gR, sI, rR, sR, rst, dgAt>>

Close ==
    /\ att = "v2"
    /\ dgAt' = rI
    /\ IF V1RetryOn /\ ShouldReconnectV1
       THEN /\ att' = "v1" /\ sI' = 0 /\ rR' = 0 /\ sR' = 0 /\ rI' = 0
       ELSE /\ att' = "failed" /\ UNCHANGED <<sI, rR, sR, rI>>
    /\ UNCHANGED <<gI, gR>>
Reject == RespRejects /\ Close /\ UNCHANGED rst
Reset ==
    /\ Live /\ rst < MaxRst /\ rst' = rst + 1
    /\ IF att = "v2" THEN Close
       ELSE /\ att' = "failed" /\ UNCHANGED <<gI, gR, sI, rR, sR, rI, dgAt>>
Finish ==
    \/ /\ att = "v2" /\ RT = "v2" /\ DoneI /\ DoneR /\ att' = "ok2"
       /\ UNCHANGED <<gI, gR, sI, rR, sR, rI, rst, dgAt>>
    \/ /\ att = "v1" /\ rR >= VM /\ att' = "ok1"
       /\ UNCHANGED <<gI, gR, sI, rR, sR, rI, rst, dgAt>>

Next == SendI \/ SendR \/ RecvR \/ RecvI \/ Reject \/ Reset \/ Finish
Spec == Init /\ [][Next]_vars
LiveSpec == Spec /\ WF_vars(SendI) /\ WF_vars(SendR) /\ WF_vars(RecvR) /\ WF_vars(RecvI) /\ WF_vars(Reject)
                 /\ WF_vars(Finish)

Downgraded == RT = "v2" /\ att \in {"v1", "ok1"}
NoDowngradeWithoutReset == rst = 0 => ~Downgraded
DowngradeOnlyBeforeFirstByte == Downgraded => dgAt = 0
NoDowngrade == ~Downgraded
Connects == <>(att \in {"ok2", "ok1"})
NotOk2 == att # "ok2"
NotOk1 == att # "ok1"
NotFailed == att # "failed"
NotFailedAfterBytes == ~(att = "failed" /\ dgAt > 0)
NotPastKey == ~(att = "v2" /\ RT # "v2" /\ rI >= K)

MaxSend == IF K + G + T + V > VM THEN K + G + T + V ELSE VM
TypeOK ==
    /\ att \in {"v2", "v1", "ok2", "ok1", "failed"}
    /\ gI \in 0..G
    /\ gR \in 0..G
    /\ sI \in 0..MaxSend
    /\ rR \in 0..MaxSend
    /\ sR \in 0..MaxSend
    /\ rI \in 0..MaxSend
    /\ rst \in 0..MaxRst
    /\ dgAt \in -1..MaxSend
=============================================================================
