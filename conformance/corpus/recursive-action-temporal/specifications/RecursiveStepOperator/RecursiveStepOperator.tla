---- MODULE RecursiveStepOperator ----
\* The recursive action takes an operator and reads a configured definition.
EXTENDS Naturals
CONSTANT C
VARIABLE x
One == 1
Set(v) == x' = v
RECURSIVE A(_, _)
A(Op(_), k) == IF k = 0 THEN Op(C - x) ELSE A(Op, k - 1)
Init == x = 0
Next == A(Set, 1)
TypeOK == x \in 0..1
Live == <>[](x = 0)
====
