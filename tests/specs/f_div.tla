---- MODULE f_div ----
EXTENDS Integers
VARIABLE x
Init == x = <<(-7) \div 2, (-7) % 2, 7 \div (-2), (-1) \div 3, (-6) % 3, -2147483647 - 1, 65536 * 32767>>
Next == UNCHANGED x
Inv == x = <<>>
Inv2 == 7 % (-2) = 1
====
