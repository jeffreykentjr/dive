---- MODULE OpenFactorInfinite ----
\* A nonempty factor does not make a product with an infinite one finite.
EXTENDS Integers, FiniteSets
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == LET s == {x, TRUE}
           p == s \X Nat
       IN ~IsFiniteSet(p)
====
