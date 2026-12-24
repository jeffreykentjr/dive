---- MODULE RecordSet ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Cardinality([a : 0..x, b : {1}])
Inv == x # 2
====
