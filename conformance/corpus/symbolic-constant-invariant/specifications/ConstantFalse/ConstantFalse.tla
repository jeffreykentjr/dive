---- MODULE ConstantFalse ----
\* A constant invariant that is FALSE is a configuration error.
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Inv == 1 = 2
Init == x = 0
Next == x' = 1 - x
====
