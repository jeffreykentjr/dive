---- MODULE TupleEntry ----
\* A function in a tuple, at a computed index.
EXTENDS Integers
VARIABLE x
F == <<[k \in 0..1 |-> \E q \in 0..1 : q <= x], [k \in 0..1 |-> \E q \in 0..1 : q <= x]>>
Init == x = 0
Next == F[x + 1][1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
