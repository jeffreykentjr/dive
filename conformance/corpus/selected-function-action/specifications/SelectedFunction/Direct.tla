---- MODULE Direct ----
\* Control: the function is applied directly.
EXTENDS Integers
VARIABLE x
F == [k \in 0..1 |-> \E q \in 0..1 : q <= x]
Init == x = 0
Next == F[1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
