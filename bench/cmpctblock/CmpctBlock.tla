---- MODULE CmpctBlock ----
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS Peers, Honest, HB, Outbound, Scens, ReqKinds, AdvBudget, EnvBudget, FetchBudget, MaxChan, MaxExtra,
          MaxInflight, DupCheckOn, CollidedMarkOn, EarlyExitOn, MerkleCheckOn, WitnessCheckOn, FailedBenignOn,
          FallbackOn, SyncGuardOn, CapOn, BlockMutCheckOn,
          FetchKeepOn, NullGuardOn, OptPunishOn, UnsolDropOn, SenderOnlyClearOn

VARIABLES scen, mempool, extra, exIt, entry, pb, inflight, have, wrong, punished, toNode, toPeer, hbSent, adv, env,
          fetches, ambScan, ambStrong

vars == <<scen, mempool, extra, exIt, entry, pb, inflight, have, wrong, punished, toNode, toPeer, hbSent, adv, env,
          fetches, ambScan, ambStrong>>

Real == <<"c", "t1", "t2">>
PoolTxs == {"t1", "t2", "x", "w"}
Txid(t) == IF t = "w" THEN "t2" ELSE t
Commit(cb) == IF cb = "cx" THEN <<"t1", "x">> ELSE <<"t1", "t2">>
NoPb == [hdr |-> FALSE, av |-> <<>>]

Sid(t) == CASE scen = "xt1" /\ t = "x" -> "t1"
            [] scen = "t1t2" /\ t = "t2" -> "t1"
            [] scen = "wt2" /\ t = "w" -> "t2"
            [] OTHER -> t

MpOK(S) == ~({"t2", "w"} \subseteq S)

Cm(pre, sids) == [type |-> "cmpct", pre |-> pre, sids |-> sids]
HonestCmpct == Cm(<<<<1, "c">>>>, <<Sid("t1"), Sid("t2")>>)
AdvCmpcts == {HonestCmpct,
              Cm(<<<<1, "c">>>>, <<Sid("t1"), Sid("x")>>),
              Cm(<<<<1, "cx">>>>, <<Sid("t1"), Sid("x")>>),
              Cm(<<<<1, "c">>>>, <<Sid("t1"), Sid("t1")>>),
              Cm(<<>>, <<Sid("c"), Sid("t1"), Sid("t2")>>),
              Cm(<<<<4, "c">>>>, <<Sid("t1"), Sid("t2")>>),
              Cm(<<>>, <<>>)}
TxnTxs == {"c", "t1", "t2", "x"}
AdvTxns == {[type |-> "blocktxn", txs |-> s] : s \in {<<>>} \cup {<<t>> : t \in TxnTxs} \cup {<<t, u>> : t, u \in TxnTxs}}
AdvBlocks == {[type |-> "block", txs |-> b] : b \in {Real, <<"c", "t1", "x">>, <<"cx", "t1", "x">>}}
AdvMsgs == AdvCmpcts \cup AdvTxns \cup AdvBlocks

TxidSeq(b) == [i \in DOMAIN b |-> Txid(b[i])]
WitnessBad(b) == Len(b) = 0 \/ b[1] \notin {"c", "cx"} \/ Tail(b) /= Commit(b[1])
Mutated(b) == (MerkleCheckOn /\ TxidSeq(b) /= TxidSeq(Real)) \/ (WitnessCheckOn /\ WitnessBad(b))
FullMutated(b) == TxidSeq(b) /= TxidSeq(Real) \/ WitnessBad(b)

Perms(S) == {f \in [1..Cardinality(S) -> S] : \A i, j \in 1..Cardinality(S) : i /= j => f[i] /= f[j]}
Elems(q) == {q[i] : i \in DOMAIN q}

NPos(m) == Len(m.sids) + Len(m.pre)
Pre(m) == {m.pre[i][1] : i \in DOMAIN m.pre}
PreOK(m) == \A i \in DOMAIN m.pre : m.pre[i][1] <= Len(m.sids) + i /\ (i > 1 => m.pre[i][1] > m.pre[i - 1][1])
Invalid(m) == (Len(m.sids) = 0 /\ Len(m.pre) = 0) \/ ~PreOK(m)
PreTx(m, p) == m.pre[CHOOSE i \in DOMAIN m.pre : m.pre[i][1] = p][2]
Avail0(m) == [p \in 1..NPos(m) |-> IF p \in Pre(m) THEN PreTx(m, p) ELSE "_"]
SlotPos(m, k) == CHOOSE p \in (1..NPos(m)) \ Pre(m) : Cardinality({q \in 1..p : q \notin Pre(m)}) = k
SidSet(m) == {m.sids[k] : k \in DOMAIN m.sids}
SidCount(m, s) == Cardinality({k \in DOMAIN m.sids : m.sids[k] = s})
SidPos(m, s) == SlotPos(m, CHOOSE k \in DOMAIN m.sids : m.sids[k] = s /\ \A j \in DOMAIN m.sids : m.sids[j] = s => j <= k)

Step(m, st, t, fromEx) ==
    IF Sid(t) \notin SidSet(m) THEN st
    ELSE LET p == SidPos(m, Sid(t))
             st1 == [st EXCEPT !.seen[p] = @ \cup {t}]
         IN IF st.src[p] = "none"
            THEN [st1 EXCEPT !.src[p] = IF fromEx THEN "ex" ELSE "mp", !.tx[p] = t, !.cnt = @ + 1]
            ELSE IF st.src[p] /= "col" /\ CollidedMarkOn /\ (~fromEx \/ st.tx[p] /= t)
                 THEN [st1 EXCEPT !.src[p] = "col", !.tx[p] = "_", !.cnt = @ - 1]
                 ELSE st1

RECURSIVE Scan(_, _, _, _)
Scan(m, st, seq, fromEx) ==
    IF seq = <<>> THEN st
    ELSE LET st2 == Step(m, st, Head(seq), fromEx)
         IN IF EarlyExitOn /\ st2.cnt = Cardinality(SidSet(m)) THEN st2 ELSE Scan(m, st2, Tail(seq), fromEx)

Filled(st) == {p \in DOMAIN st.src : st.src[p] \in {"mp", "ex"}}
AmbS(m, st) == \E p \in Filled(st) : Cardinality(st.seen[p]) >= 2 \/ SidCount(m, Sid(st.tx[p])) >= 2
AmbG(m, st) == \E p \in Filled(st) : Cardinality({t \in Elems(mempool) \cup Elems(extra) : Sid(t) = Sid(st.tx[p])}) >= 2
                                     \/ SidCount(m, Sid(st.tx[p])) >= 2

InitData(m, mo, eo) ==
    IF Invalid(m) THEN [st |-> "INVALID", avail |-> <<>>, amb |-> FALSE, ambg |-> FALSE]
    ELSE IF DupCheckOn /\ Cardinality(SidSet(m)) < Len(m.sids)
    THEN [st |-> "FAILED", avail |-> Avail0(m), amb |-> FALSE, ambg |-> FALSE]
    ELSE LET s0 == [src |-> [p \in 1..NPos(m) |-> "none"], tx |-> Avail0(m), cnt |-> 0,
                    seen |-> [p \in 1..NPos(m) |-> {}]]
             s1 == Scan(m, s0, mo, FALSE)
             s2 == Scan(m, s1, eo, TRUE)
         IN [st |-> "OK", avail |-> s2.tx, amb |-> AmbS(m, s2), ambg |-> AmbG(m, s2)]

Missing(av) == SelectSeq([i \in 1..Len(av) |-> i], LAMBDA i : av[i] = "_")

Fill(av, txs) ==
    LET miss == Missing(av) IN
    IF Len(txs) < Len(miss) THEN [st |-> "INVALID", block |-> <<>>]
    ELSE LET b == [i \in 1..Len(av) |-> IF av[i] = "_" THEN txs[Cardinality({q \in 1..i : av[q] = "_"})] ELSE av[i]]
         IN IF Len(txs) > Len(miss) THEN [st |-> "INVALID", block |-> b]
            ELSE IF Mutated(b) THEN [st |-> "FAILED", block |-> b]
            ELSE [st |-> "OK", block |-> b]

NS == [entry |-> entry, pb |-> pb, inf |-> inflight, have |-> have, wrong |-> wrong, pun |-> punished, tp |-> toPeer]
Apply(s) == /\ entry' = s.entry /\ pb' = s.pb /\ inflight' = s.inf /\ have' = s.have /\ wrong' = s.wrong
            /\ punished' = s.pun /\ toPeer' = s.tp

RemoveP(s, p) == [s EXCEPT !.entry[p] = "none", !.pb[p] = NoPb, !.inf = SelectSeq(@, LAMBDA q : q /= p)]
Punish(s, p) == [s EXCEPT !.pun = @ \cup {p}]
SendTo(s, p, m) == IF p \in Honest THEN [s EXCEPT !.tp[p] = Append(@, m)] ELSE s
ProcBlock(s, b) ==
    IF b /= Real THEN [s EXCEPT !.wrong = TRUE]
    ELSE IF s.have THEN s
    ELSE [s EXCEPT !.have = TRUE, !.entry = [q \in Peers |-> "none"], !.pb = [q \in Peers |-> NoPb], !.inf = <<>>]

OnFailed(s, p, first, keep) ==
    IF ~FailedBenignOn THEN Punish(RemoveP(s, p), p)
    ELSE IF first /\ FallbackOn
         THEN SendTo([s EXCEPT !.entry[p] = "pb", !.pb[p] = keep], p, [type |-> "getdata"])
         ELSE RemoveP(s, p)

ApplyTxns(s, p, txs) ==
    LET pbr == s.pb[p]
        first == Len(s.inf) = 0 \/ s.inf[1] = p
        r == IF Assert(pbr.hdr, "FillBlock on a null header") THEN Fill(pbr.av, txs) ELSE Fill(pbr.av, txs)
    IN IF NullGuardOn /\ ~pbr.hdr THEN Punish(RemoveP(s, p), p)
       ELSE IF r.st = "INVALID" THEN Punish(RemoveP(s, p), p)
       ELSE IF r.st = "FAILED" THEN OnFailed(s, p, first, [pbr EXCEPT !.hdr = FALSE])
       ELSE ProcBlock(RemoveP(s, p), r.block)

Ran(s, p) == /\ ~s.have
             /\ s.entry[p] /= "none" \/ p \in HB
             /\ ~(SyncGuardOn /\ s.entry[p] = "pb")

CmpctT(s, p, r) ==
    LET req == s.entry[p] /= "none"
        already == Len(s.inf)
        first == already = 0 \/ s.inf[1] = p
        s1 == IF req THEN s ELSE [s EXCEPT !.inf = Append(@, p)]
        newpb == [hdr |-> TRUE, av |-> r.avail]
        s2 == [s1 EXCEPT !.entry[p] = "pb", !.pb[p] = newpb]
        miss == Missing(r.avail)
        outb == p \in Outbound \/ \E i \in 1..already : s.inf[i] \in Outbound
        gbt == [type |-> "getblocktxn", idx |-> miss]
    IN IF s.have \/ (UnsolDropOn /\ ~req /\ p \notin HB) THEN s
       ELSE IF already < MaxInflight \/ req \/ ~CapOn
       THEN IF SyncGuardOn /\ s.entry[p] = "pb" THEN s
            ELSE IF r.st = "INVALID" THEN Punish(RemoveP(s1, p), p)
            ELSE IF r.st = "FAILED" THEN OnFailed(s1, p, first, newpb)
            ELSE IF miss = <<>> THEN ApplyTxns(s2, p, <<>>)
            ELSE IF first THEN SendTo(s2, p, gbt)
            ELSE IF p \in HB /\ (outb \/ already < MaxInflight - 1) THEN SendTo(s2, p, gbt)
            ELSE RemoveP(s1, p)
       ELSE IF r.st = "INVALID" THEN (IF OptPunishOn THEN Punish(s, p) ELSE s)
       ELSE IF r.st = "FAILED" THEN s
       ELSE LET f == Fill(r.avail, <<>>) IN IF f.st = "OK" THEN ProcBlock(s, f.block) ELSE s

Pop(p) == toNode' = [toNode EXCEPT ![p] = Tail(@)]
EnvUnch == UNCHANGED <<scen, mempool, extra, exIt, hbSent, adv, env, fetches>>

RecvCmpct(p) ==
    /\ toNode[p] /= <<>>
    /\ Head(toNode[p]).type = "cmpct"
    /\ LET r == InitData(Head(toNode[p]), mempool, extra)
           ran == Ran(NS, p) /\ r.st = "OK"
       IN /\ Apply(CmpctT(NS, p, r))
          /\ ambScan' = (ambScan \/ (ran /\ r.amb))
          /\ ambStrong' = (ambStrong \/ (ran /\ r.ambg))
    /\ Pop(p)
    /\ EnvUnch

RecvBlockTxn(p) ==
    /\ toNode[p] /= <<>>
    /\ Head(toNode[p]).type = "blocktxn"
    /\ IF entry[p] = "pb" THEN Apply(ApplyTxns(NS, p, Head(toNode[p]).txs)) ELSE Apply(NS)
    /\ Pop(p)
    /\ EnvUnch
    /\ UNCHANGED <<ambScan, ambStrong>>

RecvBlock(p) ==
    /\ toNode[p] /= <<>>
    /\ Head(toNode[p]).type = "block"
    /\ LET b == Head(toNode[p]).txs
           s0 == IF SenderOnlyClearOn THEN NS
                 ELSE [NS EXCEPT !.entry = [q \in Peers |-> "none"], !.pb = [q \in Peers |-> NoPb], !.inf = <<>>]
       IN IF BlockMutCheckOn /\ FullMutated(b) THEN Apply(Punish(RemoveP(s0, p), p))
          ELSE Apply(ProcBlock(RemoveP(s0, p), b))
    /\ Pop(p)
    /\ EnvUnch
    /\ UNCHANGED <<ambScan, ambStrong>>

NodeRecv(p) == RecvCmpct(p) \/ RecvBlockTxn(p) \/ RecvBlock(p)

Request(p, k) ==
    /\ k \in ReqKinds
    /\ ~have
    /\ inflight = <<>>
    /\ Len(toPeer[p]) < MaxChan
    /\ Apply(SendTo([NS EXCEPT !.entry[p] = "req", !.inf = Append(@, p)], p,
                    [type |-> IF k = "cmpct" THEN "getcmpct" ELSE "getdata"]))
    /\ UNCHANGED <<toNode, ambScan, ambStrong>>
    /\ UNCHANGED <<scen, mempool, extra, exIt, hbSent, adv, env, fetches>>

FetchBlock(p) ==
    /\ fetches > 0
    /\ ~have
    /\ Len(toPeer[p]) < MaxChan
    /\ IF FetchKeepOn /\ entry[p] /= "none"
       THEN Apply(SendTo(NS, p, [type |-> "getdata"]))
       ELSE Apply(SendTo([NS EXCEPT !.entry = [q \in Peers |-> IF q = p THEN "req" ELSE "none"],
                                    !.pb = [q \in Peers |-> NoPb], !.inf = <<p>>], p, [type |-> "getdata"]))
    /\ fetches' = fetches - 1
    /\ UNCHANGED <<scen, mempool, extra, exIt, hbSent, adv, env, toNode, ambScan, ambStrong>>

NodeUnch == UNCHANGED <<entry, pb, inflight, have, wrong, punished, toPeer, ambScan, ambStrong>>

MpAdd(t) ==
    /\ env > 0 /\ t \notin Elems(mempool) /\ MpOK(Elems(mempool) \cup {t})
    /\ mempool' = Append(mempool, t) /\ env' = env - 1
    /\ NodeUnch /\ UNCHANGED <<scen, extra, exIt, toNode, hbSent, adv, fetches>>

MpDel(t) ==
    /\ env > 0 /\ t \in Elems(mempool)
    /\ LET i == CHOOSE j \in DOMAIN mempool : mempool[j] = t
           n == Len(mempool)
           rest == SubSeq(mempool, 1, n - 1)
       IN mempool' = IF i = n THEN rest ELSE [rest EXCEPT ![i] = mempool[n]]
    /\ env' = env - 1
    /\ NodeUnch /\ UNCHANGED <<scen, extra, exIt, toNode, hbSent, adv, fetches>>

ExAdd(t) ==
    /\ env > 0 /\ t \notin Elems(extra) /\ MaxExtra > 0
    /\ extra' = IF Len(extra) < MaxExtra THEN Append(extra, t) ELSE [extra EXCEPT ![exIt + 1] = t]
    /\ exIt' = (exIt + 1) % MaxExtra
    /\ env' = env - 1
    /\ NodeUnch /\ UNCHANGED <<scen, mempool, toNode, hbSent, adv, fetches>>

HbAnnounce(p) ==
    /\ p \in Honest \cap HB
    /\ hbSent[p] \in {0, 1}
    /\ Len(toNode[p]) < MaxChan
    /\ toNode' = [toNode EXCEPT ![p] = Append(@, HonestCmpct)]
    /\ hbSent' = [hbSent EXCEPT ![p] = @ + 1]
    /\ NodeUnch /\ UNCHANGED <<scen, mempool, extra, exIt, adv, env, fetches>>

Reply(q) == CASE q.type = "getcmpct" -> HonestCmpct
              [] q.type = "getdata" -> [type |-> "block", txs |-> Real]
              [] OTHER -> [type |-> "blocktxn", txs |-> [i \in DOMAIN q.idx |-> Real[q.idx[i]]]]

Serve(p) ==
    /\ p \in Honest
    /\ toPeer[p] /= <<>>
    /\ Len(toNode[p]) < MaxChan
    /\ toNode' = [toNode EXCEPT ![p] = Append(@, Reply(Head(toPeer[p])))]
    /\ toPeer' = [toPeer EXCEPT ![p] = Tail(@)]
    /\ UNCHANGED <<entry, pb, inflight, have, wrong, punished, ambScan, ambStrong>>
    /\ UNCHANGED <<scen, mempool, extra, exIt, hbSent, adv, env, fetches>>

AdvSend(p) ==
    /\ p \notin Honest
    /\ adv > 0
    /\ Len(toNode[p]) < MaxChan
    /\ \E m \in AdvMsgs : toNode' = [toNode EXCEPT ![p] = Append(@, m)]
    /\ adv' = adv - 1
    /\ NodeUnch /\ UNCHANGED <<scen, mempool, extra, exIt, hbSent, env, fetches>>

Init ==
    /\ scen \in Scens
    /\ mempool \in UNION {Perms(S) : S \in {S \in SUBSET PoolTxs : MpOK(S)}}
    /\ extra \in UNION {Perms(S) : S \in {S \in SUBSET PoolTxs : Cardinality(S) <= MaxExtra}}
    /\ exIt \in IF Len(extra) < MaxExtra \/ MaxExtra = 0 THEN {Len(extra)} ELSE 0..(MaxExtra - 1)
    /\ entry = [p \in Peers |-> "none"]
    /\ pb = [p \in Peers |-> NoPb]
    /\ inflight = <<>>
    /\ have = FALSE
    /\ wrong = FALSE
    /\ punished = {}
    /\ toNode = [p \in Peers |-> <<>>]
    /\ toPeer = [p \in Peers |-> <<>>]
    /\ hbSent = [q \in Peers |-> 0]
    /\ adv = AdvBudget
    /\ env = EnvBudget
    /\ fetches = FetchBudget
    /\ ambScan = FALSE
    /\ ambStrong = FALSE

Next ==
    \/ \E p \in Peers : NodeRecv(p) \/ HbAnnounce(p) \/ Serve(p) \/ AdvSend(p) \/ FetchBlock(p)
    \/ \E p \in Peers, k \in {"cmpct", "block"} : Request(p, k)
    \/ \E t \in PoolTxs : MpAdd(t) \/ MpDel(t) \/ ExAdd(t)

Spec == Init /\ [][Next]_vars

RecvStep(p) == toNode[p] /= <<>> /\ Pop(p)

LiveSpec == Spec /\ \A p \in Peers : WF_toNode(RecvStep(p)) /\ WF_vars(Serve(p)) /\ WF_vars(HbAnnounce(p))

NoWrongBlock == ~wrong
NoPunishHonest == punished \cap Honest = {}
NoAmbiguousUse == ~ambScan
NoAmbiguousUseGlobal == ~ambStrong
Delivered == <>have

Txs == {"c", "cx", "t1", "t2", "x", "w"}
Msgs == [type : {"cmpct"}, pre : Seq((1..4) \X {"c", "cx"}), sids : Seq(Txs)]
        \cup [type : {"blocktxn", "block"}, txs : Seq(Txs)]
        \cup [type : {"getdata", "getcmpct"}]
        \cup [type : {"getblocktxn"}, idx : Seq(1..3)]
MsgOK(m) == m.type = "cmpct" => Len(m.pre) <= 1 /\ Len(m.sids) <= 3
TypeOK ==
    /\ scen \in Scens
    /\ mempool \in Seq(PoolTxs)
    /\ extra \in Seq(PoolTxs)
    /\ exIt \in 0..MaxExtra
    /\ entry \in [Peers -> {"none", "pb", "req"}]
    /\ pb \in [Peers -> [hdr : BOOLEAN, av : Seq(Txs \cup {"_"})]]
    /\ inflight \in Seq(Peers)
    /\ have \in BOOLEAN
    /\ wrong \in BOOLEAN
    /\ punished \subseteq Peers
    /\ toNode \in [Peers -> Seq(Msgs)]
    /\ toPeer \in [Peers -> Seq(Msgs)]
    /\ hbSent \in [Peers -> 0..2]
    /\ adv \in 0..AdvBudget
    /\ env \in 0..EnvBudget
    /\ fetches \in 0..FetchBudget
    /\ ambScan \in BOOLEAN
    /\ ambStrong \in BOOLEAN
    /\ Len(mempool) <= 3 /\ Len(extra) <= MaxExtra /\ Len(inflight) <= Cardinality(Peers)
    /\ \A p \in Peers : /\ Len(pb[p].av) <= 3 /\ Len(toNode[p]) <= MaxChan /\ Len(toPeer[p]) <= MaxChan + 1
                       /\ \A i \in DOMAIN toNode[p] : MsgOK(toNode[p][i])
InflightOK == /\ Len(inflight) <= MaxInflight
              /\ \A i, j \in DOMAIN inflight : i /= j => inflight[i] /= inflight[j]
              /\ \A p \in Peers : entry[p] /= "none" <=> \E i \in DOMAIN inflight : inflight[i] = p

WitHave == ~have
WitPunish == punished = {}
WitFallback == ~\E p \in Peers : entry[p] = "pb" /\ ~pb[p].hdr
WitCollided == ~\E p \in Peers : /\ entry[p] = "pb" /\ pb[p].hdr /\ scen = "xt1" /\ Len(pb[p].av) = 3
                                 /\ pb[p].av[2] = "_" /\ {"t1", "x"} \subseteq Elems(mempool) \cup Elems(extra)

CmpctFrom(p) == toNode[p] /= <<>> /\ Head(toNode[p]).type = "cmpct" /\ toNode'[p] = Tail(toNode[p])
ActTemp == \E p \in Peers : CmpctFrom(p) /\ entry[p] = "none" /\ Len(inflight) >= MaxInflight /\ have'
ActTempNoUse == \E p \in Peers : /\ CmpctFrom(p) /\ entry[p] = "none" /\ Len(inflight) >= MaxInflight
                                 /\ ~have /\ ~have' /\ punished' = punished
ActReserved == \E p \in Peers : /\ CmpctFrom(p) /\ entry[p] = "none" /\ p \in HB \ Outbound /\ ~have /\ ~have'
                                /\ Len(inflight) = MaxInflight - 1 /\ Len(inflight) >= 1
                                /\ \A i \in DOMAIN inflight : inflight[i] \notin Outbound
                                /\ scen = "distinct" /\ Head(toNode[p]) = HonestCmpct /\ inflight' = inflight
ActSyncing == \E p \in Peers : CmpctFrom(p) /\ entry[p] = "pb" /\ ~have
ActReqReset == \E p \in Peers : CmpctFrom(p) /\ entry[p] = "req" /\ entry'[p] = "pb"
ActInitFailed == \E p \in Peers : /\ CmpctFrom(p) /\ entry'[p] = "pb" /\ pb'[p].hdr
                                  /\ Len(toPeer'[p]) > Len(toPeer[p])
                                  /\ toPeer'[p][Len(toPeer'[p])].type = "getdata"
ActStaleTxn == \E p \in Peers : /\ toNode[p] /= <<>> /\ Head(toNode[p]).type = "blocktxn" /\ entry[p] /= "pb"
                                /\ toNode'[p] = Tail(toNode[p])
NotTemp == [][~ActTemp]_vars
NotTempNoUse == [][~ActTempNoUse]_vars
NotReserved == [][~ActReserved]_vars
NotSyncing == [][~ActSyncing]_vars
NotReqReset == [][~ActReqReset]_vars
NotInitFailed == [][~ActInitFailed]_vars
NotStaleTxn == [][~ActStaleTxn]_vars
InvalidPunished == [][\A p \in Peers : (CmpctFrom(p) /\ Invalid(Head(toNode[p])) /\ ~have /\ (entry[p] /= "none" \/ p \in HB)
                                       /\ entry[p] /= "pb") => p \in punished']_vars
NoUnsolicitedPb == [][\A p \in Peers \ HB : entry[p] = "none" => entry'[p] /= "pb"]_vars
====
