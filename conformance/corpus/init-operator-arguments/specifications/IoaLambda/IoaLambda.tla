---- MODULE IoaLambda ----
EXTENDS Naturals
VARIABLE x
Set(P(_)) == P(1)
Init == Set(LAMBDA v : x = v)
Next == x' = x + 1
Inv == x < 4
====
