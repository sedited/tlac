---- MODULE LeInit ----
VARIABLE x
Init == x = <<0, 0>>
Next == FALSE
Spec == Init /\ [][Next]_x
Live == []((x[3] = 0) => <>TRUE)
====
