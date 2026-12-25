---- MODULE LocalOpArg ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
F(Op(_), v) == \A z \in {v} : Op(z)
G(n) == LET H(y) == y > n IN F(H, n + 1)
Inv == G(x)
====
