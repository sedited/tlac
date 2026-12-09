---- MODULE s_uchoose ----
EXTENDS Naturals
CONSTANT None
VARIABLE x
NoVal == CHOOSE v : v \notin 0..3
Other == CHOOSE v : v \notin 0..3
Init == x = NoVal
Next == x' = IF x = NoVal THEN 0 ELSE IF x < 3 THEN x + 1 ELSE IF None = 1 THEN Other ELSE NoVal
====
