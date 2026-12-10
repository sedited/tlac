---- MODULE ini_letmemo ----
EXTENDS Integers
VARIABLE s
Init == LET t == s IN (s \in 0..1 /\ t < 1)
Next == UNCHANGED s
====
