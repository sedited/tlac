---- MODULE q_tstr ----
EXTENDS Naturals, Sequences
CONSTANT Ops
VARIABLE h
CT == {"T", "F"} \X (0..1) \X SUBSET {1}
S2 == {"ab", "cd"}
ST == {<<"a", "b">>, <<"c", "d">>}
Init == h = <<>>
Next == Len(h) < 3 /\ \E c \in {<<"F", 0, {}>>, <<"T", 1, {1}>>} : h' = h \o <<"OP_1">> \o <<c>>
SeqCup == h \in Seq(Ops \cup CT)
Conv == Len(h) >= 0 /\ <<"a", "b">> = "ab" /\ <<"a", "c">> \notin S2 /\ "ab" \in {<<"a", "b">>}
Ord == Len(h) >= 0 /\ <<"a", "b">> \notin S2
Lit == Len(h) = 0 \/ h[2] \notin {"P0", "OP_1", "OP_2", "x", "y"}
Eager == Len(h) = 0 \/ "ab" \notin ST \cup S2
====
