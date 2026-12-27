---- MODULE Argument ----
\* A function in a record passed to an operator.
EXTENDS Integers
VARIABLE x
Use(r) == r.a[1 - x]
Init == x = 0
Next == Use([a |-> [k \in 0..1 |-> \E q \in 0..1 : q <= x]]) /\ x' = 1 - x
Inv == x \in 0..2
====
