---- MODULE RecordWitness ----
\* A function in the record a definition names (#2505).
EXTENDS Integers
VARIABLE x
F == [a |-> [k \in 0..1 |-> \E q \in 0..1 : q <= x]]
Init == x = 0
Next == (F.a[1 - x] /\ x' = 1 - x) \/ UNCHANGED x
Inv == x \in 0..2
====
