---- MODULE o_applazy ----
EXTENDS Naturals, Sequences
VARIABLE s
Init == s = <<>>
Next == Len(s) < 2 /\ (s' = Append(s, SUBSET {Len(s)}) \/ s' = Append(s, {{}, {Len(s)}}))
====
