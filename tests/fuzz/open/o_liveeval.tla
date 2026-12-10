---- MODULE o_liveeval ----
VARIABLE x
Init == x = <<0, 0>>
Next == FALSE
Spec == Init /\ [][Next]_x
Live == []((0 = x) => <>TRUE)
====
