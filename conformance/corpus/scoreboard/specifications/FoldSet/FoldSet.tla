---- MODULE FoldSet ----
EXTENDS Naturals, FiniteSetsExt
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = SumSet({x}) + 1
Inv == x # 2
====
