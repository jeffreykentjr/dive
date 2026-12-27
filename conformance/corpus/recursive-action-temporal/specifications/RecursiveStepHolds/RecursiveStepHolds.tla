---- MODULE RecursiveStepHolds ----
\* The twin of RecursiveStep: the property holds.
EXTENDS Naturals
VARIABLE x
RECURSIVE A(_)
A(k) == IF k = 0 THEN x' = 0 ELSE A(k - 1)
Init == x = 0
Next == A(1)
TypeOK == x \in 0..1
Live == <>[](x = 0)
====
