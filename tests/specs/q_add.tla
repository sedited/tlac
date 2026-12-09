---- MODULE q_add ----
CONSTANTS m1
VARIABLE s
Init == s = {1}
NextStr == "a" \notin s /\ s' = s \cup {"a"}
NextMv == m1 \notin s /\ s' = s \cup {m1}
====
