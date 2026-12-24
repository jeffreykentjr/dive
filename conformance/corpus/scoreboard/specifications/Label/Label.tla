---- MODULE Label ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = lbl:: x + 1
Inv == x # 2
====
