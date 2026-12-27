---- MODULE OpenFactorUnion ----
\* A union is finite where both sides are, whatever the first holds.
EXTENDS Integers, FiniteSets
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == LET s == {x, TRUE}
           p == s \X {}
       IN IsFiniteSet(p \cup {x}) => x = 0
====
