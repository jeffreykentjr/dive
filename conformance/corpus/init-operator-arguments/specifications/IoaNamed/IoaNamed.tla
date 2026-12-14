---- MODULE IoaNamed ----
EXTENDS Naturals
VARIABLE x
Set(P(_)) == P(1)
Eq(v) == x = v
Init == Set(Eq)
Next == x' = x + 1
Inv == x < 4
====
