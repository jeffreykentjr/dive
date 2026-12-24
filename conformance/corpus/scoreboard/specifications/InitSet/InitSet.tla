---- MODULE InitSet ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x \in {0, 1}
Next == x < 3 /\ x' = x + 1
Inv == x # 2
====
