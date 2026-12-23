---- MODULE BagsProbe ----
EXTENDS Naturals, Bags
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = BagCardinality(SetToBag({x})) + x
Inv == x # 2
====
