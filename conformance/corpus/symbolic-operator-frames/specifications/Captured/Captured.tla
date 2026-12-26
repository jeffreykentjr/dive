---- MODULE Captured ----
EXTENDS Naturals
VARIABLE x

Init == x = 0
Run(Op(_), v) == Op(v + 1)
Forward(F(_), w) == Run(F, w)
Local(k) == LET Move(y) == x' = y + k IN Forward(Move, x)
Inline(k) == x' = Forward(LAMBDA y : y + k, x)

ByName == x < 4 /\ Local(1)
ByLambda == x < 4 /\ Inline(1)
Safe == x \in {0, 2, 4}
Bad == x < 4
====
