---- MODULE FunctionSet ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' \in {f[0] : f \in [{0} -> {x + 1}]}
Inv == x # 2
====
