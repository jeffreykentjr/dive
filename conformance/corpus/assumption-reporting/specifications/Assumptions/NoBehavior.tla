---- MODULE NoBehavior ----
EXTENDS Naturals, TLC
CONSTANT N
RECURSIVE Sum(_)
Sum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)
ASSUME PrintT(<<"sum", Sum(N)>>)
ASSUME \A x \in 1..N : x <= Sum(x)
====
