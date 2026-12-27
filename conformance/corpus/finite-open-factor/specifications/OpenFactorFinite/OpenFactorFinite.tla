---- MODULE OpenFactorFinite ----
\* A product is finite whether or not a factor's elements are equal.
EXTENDS Integers, FiniteSets
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == LET s == {x, TRUE}
           p == s \X {x}
       IN IsFiniteSet(p) => x = 0
====
