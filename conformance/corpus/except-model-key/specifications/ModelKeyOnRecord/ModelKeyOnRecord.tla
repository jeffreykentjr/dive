---- MODULE ModelKeyOnRecord ----
\* A model value is no field name, so the record is unchanged (D-069).
EXTENDS Naturals
CONSTANT m1
VARIABLE x
TypeOK == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == [[a |-> x] EXCEPT ![m1] = 2] = [a |-> x]
====
