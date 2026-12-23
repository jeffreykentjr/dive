---- MODULE Subset ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Cardinality(CHOOSE S \in SUBSET (0..x) : S = 0..x)
Inv == x # 2
====
