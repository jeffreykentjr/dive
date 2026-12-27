---- MODULE NestedFunction ----
\* A function in a function.
EXTENDS Integers
VARIABLE x
F == [j \in 0..1 |-> [k \in 0..1 |-> \E q \in 0..1 : q <= x]]
Init == x = 0
Next == F[0][1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
