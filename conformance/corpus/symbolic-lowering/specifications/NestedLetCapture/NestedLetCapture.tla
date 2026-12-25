---- MODULE NestedLetCapture ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
F(n) == LET G(m) == LET H == m + n IN H IN {G(k) : k \in {n, n + 1}}
Inv == F(x) = {2 * x, 2 * x + 1}
====
