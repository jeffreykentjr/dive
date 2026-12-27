---- MODULE NestedRecord ----
\* A function two records deep.
EXTENDS Integers
VARIABLE x
F == [c |-> [a |-> [k \in 0..1 |-> \E q \in 0..1 : q <= x]]]
Init == x = 0
Next == F.c.a[1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
