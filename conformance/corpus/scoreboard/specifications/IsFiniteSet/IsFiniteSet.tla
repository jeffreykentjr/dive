---- MODULE IsFiniteSet ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = IF IsFiniteSet({x}) THEN x + 1 ELSE 0
Inv == x # 2
====
