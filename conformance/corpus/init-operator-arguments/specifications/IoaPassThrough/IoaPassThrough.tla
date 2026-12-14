---- MODULE IoaPassThrough ----
EXTENDS Naturals
VARIABLE x
Set(P(_)) == P(1)
Twice(P(_)) == Set(P)
Init == Twice(LAMBDA v : x = v)
Next == x' = x + 1
Inv == x < 4
====
