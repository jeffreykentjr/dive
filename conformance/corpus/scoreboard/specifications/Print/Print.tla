---- MODULE Print ----
EXTENDS Naturals, TLC
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Print(x, x + 1) /\ PrintT(x)
Inv == x # 2
====
