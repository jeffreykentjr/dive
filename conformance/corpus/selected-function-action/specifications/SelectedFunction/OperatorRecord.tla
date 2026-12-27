---- MODULE OperatorRecord ----
\* A function in the record an operator returns.
EXTENDS Integers
VARIABLE x
F(z) == [a |-> [k \in 0..1 |-> \E q \in 0..1 : q <= z]]
Init == x = 0
Next == F(x).a[1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
