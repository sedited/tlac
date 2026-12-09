---- MODULE m_flight ----
EXTENDS Naturals, FiniteSets
VARIABLES sent, acked
Init == sent = {} /\ acked = {}
Next == \/ \E m \in (1..4) \ sent : m <= Cardinality(acked) + 2 /\ sent' = sent \cup {m} /\ acked' = acked
        \/ \E m \in sent \ acked : acked' = acked \cup {m} /\ sent' = sent
InFlight == Cardinality(sent \ acked)
FlightLe == InFlight <= 2
FlightLt == InFlight <= 1
====
