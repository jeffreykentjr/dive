---- MODULE ActionConstraint ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x # 3
Short == x' < 3
====
