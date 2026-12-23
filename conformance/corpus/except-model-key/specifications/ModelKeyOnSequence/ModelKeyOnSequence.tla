---- MODULE ModelKeyOnSequence ----
\* A model value is no position, so the tuple is unchanged (D-069).
EXTENDS Naturals
CONSTANT m1
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == [<<x, x>> EXCEPT ![m1] = 2] = <<x, x>>
====
