---- MODULE FunctionSet ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Cardinality([0..x -> {1}]) + x
Inv == x # 2
====
