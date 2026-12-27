---- MODULE OpenFactorFiniteHolds ----
\* The twin of OpenFactorFinite: the product is finite in every state.
EXTENDS Integers, FiniteSets
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == LET s == {x, TRUE}
           p == s \X {x}
       IN IsFiniteSet(p)
====
