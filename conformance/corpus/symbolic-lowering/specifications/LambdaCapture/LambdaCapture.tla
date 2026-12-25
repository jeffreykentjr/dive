---- MODULE LambdaCapture ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
F(Op(_), v) == Op(v)
G(n) == F(LAMBDA y : y + n, 1)
Inv == G(x) = x + 1
====
