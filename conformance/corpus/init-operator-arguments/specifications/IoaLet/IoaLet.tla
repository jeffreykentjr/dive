---- MODULE IoaLet ----
EXTENDS Naturals
VARIABLE x
Set(P(_)) == P(1)
Init == LET Q(v) == x = v IN Set(Q)
Next == x' = x + 1
Inv == x < 4
====
