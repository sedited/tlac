---- MODULE s_inst ----
EXTENDS Naturals
VARIABLE y, w
Small == {0, 1}
SmallNat == 0 .. 3
INSTANCE s_inner WITH x <- y, N <- 2 + 2, S <- Small
====
