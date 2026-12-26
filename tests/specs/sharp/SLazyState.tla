---- MODULE SLazyState ----
EXTENDS Naturals

VARIABLE x

InitSubCup == x = SUBSET {1}
NextSubCup == x' = x \cup {{}}

InitFcnCup == x = [1..1 -> {1, 2}]
NextFcnCup == x' = x \cup {[i \in 1..1 |-> 1]}

InitProdDiff == x = {1} \X {1, 2}
NextProdDiff == x' = (({1} \X {1, 2, 3}) \ {<<1, 3>>})
====
