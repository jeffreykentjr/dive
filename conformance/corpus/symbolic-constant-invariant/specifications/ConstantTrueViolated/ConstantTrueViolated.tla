---- MODULE ConstantTrueViolated ----
\* Mutant of ConstantTrue: the invariant on the state fails.
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Inv == TRUE
Init == x = 0
Next == x' = x + 1
====
