---- MODULE Domain ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Cardinality(DOMAIN [i \in 0..x |-> 0])
Inv == x # 2
====
