---- MODULE lz_at ----
EXTENDS Naturals, Sequences
CONSTANTS A, B
VARIABLES x, src
Keys == {A, B}
Vals(s) == [k \in Keys |-> s[IF k = A THEN 1 ELSE 2]]
Set(m, k, v) == [m EXCEPT ![k] = v]
Twice(m) == Set(Set(m, A, 7), B, 8)
Upd(r) == [r EXCEPT !.o = Set(@, A, 5), !.n = @ + 1]
Later(r) == [r EXCEPT !.p = Vals(src), !.p = Set(@, B, 6)]
Nested(r) == [r EXCEPT !.q.o = Twice(@)]
Start == [o |-> Vals(src), n |-> 0, p |-> <<>>, q |-> [o |-> Vals(src)]]
Init == x = 0 /\ src = <<1, 2>>
Next == /\ x = 0
        /\ LET r == Nested(Later(Upd(Start)))
           IN x' = 10000 * r.o[A] + 1000 * r.p[B] + 100 * r.q.o[A] + 10 * r.q.o[B] + r.n
        /\ UNCHANGED src
Inv == x \in {0, 56781}
Spec == Init /\ [][Next]_<<x, src>>
====
