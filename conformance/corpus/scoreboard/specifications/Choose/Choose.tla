---- MODULE Choose ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = CHOOSE y \in 0..4 : y = x + 1
Inv == x # 2
====
