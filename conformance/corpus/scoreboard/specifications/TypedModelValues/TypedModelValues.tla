---- MODULE TypedModelValues ----
EXTENDS Naturals, FiniteSets
CONSTANT Procs
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Cardinality(Procs) + x - 1
Inv == x # 2
====
