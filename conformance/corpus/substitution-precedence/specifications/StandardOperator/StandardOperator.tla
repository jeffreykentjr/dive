---- MODULE StandardOperator ----
EXTENDS Naturals, Sequences
VARIABLE x
M1(q) == 2
M2(q) == 3
Init == x = 0
Next == x' = (x + Len(<<1>>)) % 16
====
