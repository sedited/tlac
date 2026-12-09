------------------------------- MODULE TxRequest -------------------------------
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Peers, Hashes, MaxT, Interval, Delays,
          ReselectOn, SwapOn, DeleteCompletedOn, DemoteOldBestOn, CompleteOldReqOn, ArbitraryReq, TimeBack,
          ReqOnlyBestOn, DemoteOnBackOn

N == Cardinality(Peers)
TMax == MaxT + Interval
Keys == Peers \X Hashes
None == [st |-> "-", t |-> 0, pref |-> FALSE]

VARIABLES
    ann,
    now,
    rank,
    phase,
    gp,
    everReq,
    bad

vars == <<ann, now, rank, phase, gp, everReq, bad>>

Expiry == IF now + Interval > TMax THEN TMax ELSE now + Interval

Perms == {f \in [Peers -> 1..N] : \A p, q \in Peers : p # q => f[p] # f[q]}

St(e, p, h) == e[<<p, h>>].st
Has(e, p, h) == St(e, p, h) # "-"
Prio(e, p, h) == IF e[<<p, h>>].pref THEN N + rank[h][p] ELSE rank[h][p]
InSt(e, h, S) == {p \in Peers : St(e, p, h) \in S}
SetSt(e, p, h, s) == [e EXCEPT ![<<p, h>>].st = s]
DelAll(e, h) == [k \in Keys |-> IF k[2] = h THEN None ELSE e[k]]
BestReady(e, h) == CHOOSE r \in InSt(e, h, {"R"}) : \A q \in InSt(e, h, {"R"}) : Prio(e, q, h) <= Prio(e, r, h)

PromoteReady(e, p, h) ==
    LET e1 == SetSt(e, p, h, "R")
        higher == \E q \in InSt(e1, h, {"R"}) \ {p} : Prio(e1, q, h) > Prio(e1, p, h)
    IN IF higher THEN e1
       ELSE IF InSt(e1, h, {"B", "Q"}) = {} THEN SetSt(e1, p, h, "B")
       ELSE IF InSt(e1, h, {"B"}) # {} /\ SwapOn THEN
           LET b == CHOOSE b \in InSt(e1, h, {"B"}) : TRUE
           IN IF Prio(e1, p, h) > Prio(e1, b, h) THEN SetSt(SetSt(e1, b, h, "R"), p, h, "B") ELSE e1
       ELSE e1

ChangeAndReselect(e, p, h, new) ==
    IF St(e, p, h) \in {"B", "Q"} /\ ReselectOn /\ InSt(e, h, {"R"}) # {}
    THEN SetSt(SetSt(e, BestReady(e, h), h, "B"), p, h, new)
    ELSE SetSt(e, p, h, new)

MakeCompleted(e, p, h) ==
    IF St(e, p, h) \in {"-", "C"} THEN e
    ELSE IF DeleteCompletedOn /\ InSt(e, h, {"D", "R", "B", "Q"}) = {p} THEN DelAll(e, h)
    ELSE ChangeAndReselect(e, p, h, "C")

DiscOne(e, p, h) ==
    LET e2 == MakeCompleted(e, p, h)
    IN IF Has(e2, p, h) THEN [e2 EXCEPT ![<<p, h>>] = None] ELSE e2
RECURSIVE DiscFold(_, _, _)
DiscFold(e, p, hs) == IF hs = {} THEN e ELSE LET h == CHOOSE h \in hs : TRUE IN DiscFold(DiscOne(e, p, h), p, hs \ {h})

Init ==
    /\ ann = [k \in Keys |-> None]
    /\ now = 0
    /\ rank \in [Hashes -> Perms]
    /\ phase = "idle" /\ gp = CHOOSE p \in Peers : TRUE
    /\ everReq = {}
    /\ bad = FALSE

Inv(p, h, pref, d) ==
    /\ phase = "idle" /\ ~Has(ann, p, h) /\ now + d <= MaxT
    /\ ann' = [ann EXCEPT ![<<p, h>>] = [st |-> "D", t |-> now + d, pref |-> pref]]
    /\ UNCHANGED <<now, rank, phase, gp, everReq, bad>>

Disc(p) ==
    /\ phase = "idle" /\ \E h \in Hashes : Has(ann, p, h)
    /\ LET e == DiscFold(ann, p, Hashes) IN
       /\ ann' = e
       /\ everReq' = {k \in everReq : e[k].st # "-"}
    /\ UNCHANGED <<now, rank, phase, gp, bad>>

Forget(h) ==
    /\ phase = "idle" /\ \E p \in Peers : Has(ann, p, h)
    /\ ann' = DelAll(ann, h)
    /\ everReq' = {k \in everReq : k[2] # h}
    /\ UNCHANGED <<now, rank, phase, gp, bad>>

Resp(p, h) ==
    /\ phase = "idle" /\ St(ann, p, h) \in {"D", "R", "B", "Q"}
    /\ LET e == MakeCompleted(ann, p, h) IN
       /\ ann' = e
       /\ everReq' = {k \in everReq : e[k].st # "-"}
    /\ UNCHANGED <<now, rank, phase, gp, bad>>

ArbReq(p, h) ==
    /\ ArbitraryReq /\ phase = "idle" /\ St(ann, p, h) \in {"D", "R"}
    /\ LET e1 == IF InSt(ann, h, {"B"}) # {} /\ DemoteOldBestOn THEN SetSt(ann, CHOOSE b \in InSt(ann, h, {"B"}) : TRUE, h, "R")
                 ELSE IF InSt(ann, h, {"Q"}) # {} /\ CompleteOldReqOn THEN SetSt(ann, CHOOSE q \in InSt(ann, h, {"Q"}) : TRUE, h, "C")
                 ELSE ann
       IN ann' = [e1 EXCEPT ![<<p, h>>].st = "Q", ![<<p, h>>].t = Expiry]
    /\ bad' = (bad \/ <<p, h>> \in everReq)
    /\ everReq' = everReq \cup {<<p, h>>}
    /\ UNCHANGED <<now, rank, phase, gp>>

GetReq(p) ==
    /\ phase = "idle"
    /\ phase' = "fwd" /\ gp' = p
    /\ UNCHANGED <<ann, now, rank, everReq, bad>>

Tick ==
    /\ phase = "idle" /\ now < TMax
    /\ now' = now + 1
    /\ UNCHANGED <<ann, rank, phase, gp, everReq, bad>>

Back ==
    /\ TimeBack /\ phase = "idle" /\ now > 0
    /\ now' = now - 1
    /\ UNCHANGED <<ann, rank, phase, gp, everReq, bad>>

DueF == {k \in Keys : ann[k].st \in {"D", "Q"} /\ ann[k].t <= now}
Fwd ==
    /\ phase = "fwd"
    /\ IF DueF = {} THEN /\ phase' = "back" /\ UNCHANGED <<ann, everReq>>
       ELSE \E k \in DueF :
              /\ \A j \in DueF : ann[k].t <= ann[j].t
              /\ LET e == IF ann[k].st = "D" THEN PromoteReady(ann, k[1], k[2]) ELSE MakeCompleted(ann, k[1], k[2]) IN
                 /\ ann' = e
                 /\ everReq' = {x \in everReq : e[x].st # "-"}
              /\ UNCHANGED phase
    /\ UNCHANGED <<now, rank, gp, bad>>

DueB == {k \in Keys : ann[k].st \in {"R", "B"} /\ ann[k].t > now}
BackStep ==
    /\ phase = "back"
    /\ IF DueB = {} \/ ~DemoteOnBackOn THEN /\ phase' = "pick" /\ UNCHANGED ann
       ELSE \E k \in DueB :
              /\ \A j \in DueB : ann[k].t >= ann[j].t
              /\ ann' = ChangeAndReselect(ann, k[1], k[2], "D")
              /\ UNCHANGED phase
    /\ UNCHANGED <<now, rank, gp, everReq, bad>>

Pick ==
    /\ phase = "pick"
    /\ LET sel == {h \in Hashes : St(ann, gp, h) = "B" \/ (~ReqOnlyBestOn /\ St(ann, gp, h) = "C" /\ InSt(ann, h, {"B", "Q"}) = {})} IN
       /\ ann' = [k \in Keys |-> IF k[1] = gp /\ k[2] \in sel THEN [ann[k] EXCEPT !.st = "Q", !.t = Expiry] ELSE ann[k]]
       /\ bad' = (bad \/ \E h \in sel : <<gp, h>> \in everReq)
       /\ everReq' = everReq \cup {<<gp, h>> : h \in sel}
    /\ phase' = "idle"
    /\ UNCHANGED <<now, rank, gp>>

Next ==
    \/ \E p \in Peers, h \in Hashes, pref \in BOOLEAN, d \in Delays : Inv(p, h, pref, d)
    \/ \E p \in Peers : Disc(p) \/ GetReq(p)
    \/ \E h \in Hashes : Forget(h)
    \/ \E p \in Peers, h \in Hashes : Resp(p, h) \/ ArbReq(p, h)
    \/ Tick \/ Back \/ Fwd \/ BackStep \/ Pick

Spec == Init /\ [][Next]_vars

PeerSym == Permutations(Peers)

LiveSpec == Spec /\ WF_vars(Fwd) /\ WF_vars(BackStep) /\ WF_vars(Pick) /\ SF_vars(Tick) /\ \A p \in Peers : SF_vars(GetReq(p))

-----------------------------------------------------------------------------
TypeOK ==
    /\ ann \in [Keys -> [st : {"-", "D", "R", "B", "Q", "C"}, t : 0..TMax, pref : BOOLEAN]]
    /\ now \in 0..TMax
    /\ rank \in [Hashes -> [Peers -> 1..N]]
    /\ phase \in {"idle", "fwd", "back", "pick"}
    /\ gp \in Peers
    /\ everReq \subseteq Keys
    /\ bad \in BOOLEAN
OneSelected == phase = "idle" => \A h \in Hashes : Cardinality(InSt(ann, h, {"B", "Q"})) <= 1
BestIsMax == phase = "idle" => \A h \in Hashes : \A b \in InSt(ann, h, {"B"}), r \in InSt(ann, h, {"R"}) : Prio(ann, r, h) < Prio(ann, b, h)
SelectedIfSelectable == phase = "idle" => \A h \in Hashes : (InSt(ann, h, {"R"}) # {} /\ InSt(ann, h, {"Q"}) = {}) => InSt(ann, h, {"B"}) # {}
NoOnlyCompleted == phase = "idle" => \A h \in Hashes : InSt(ann, h, {"C"}) # {} => InSt(ann, h, {"D", "R", "B", "Q"}) # {}
TimeOK == phase = "pick" => \A k \in Keys :
    /\ (ann[k].st = "D" => ann[k].t > now)
    /\ (ann[k].st \in {"R", "B"} => ann[k].t <= now)
    /\ (ann[k].st = "Q" => ann[k].t > now)
RequestOnce == ~bad

WRequested == \A h \in Hashes : InSt(ann, h, {"Q"}) = {}
WCompleted == \A h \in Hashes : InSt(ann, h, {"C"}) = {}
WBestAndReady == \A h \in Hashes : InSt(ann, h, {"B"}) = {} \/ InSt(ann, h, {"R"}) = {}
WReqAndCompleted == \A h \in Hashes : InSt(ann, h, {"Q"}) = {} \/ InSt(ann, h, {"C"}) = {}
WPickBest == phase = "pick" => \A h \in Hashes : InSt(ann, h, {"B"}) = {}

CandidateServed == \A h \in Hashes : (InSt(ann, h, {"D", "R", "B"}) # {}) ~> (InSt(ann, h, {"Q"}) # {} \/ InSt(ann, h, {"D", "R", "B"}) = {})
RequestEnds == \A h \in Hashes, p \in Peers : (St(ann, p, h) = "Q") ~> (St(ann, p, h) # "Q")

=============================================================================
