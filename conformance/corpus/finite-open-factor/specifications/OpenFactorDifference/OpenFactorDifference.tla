---- MODULE OpenFactorDifference ----
\* A difference is finite where its first set is.
EXTENDS Integers, FiniteSets
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == LET s == {x, TRUE}
           p == s \X {}
       IN IsFiniteSet(p \ {x}) => x = 0
====
