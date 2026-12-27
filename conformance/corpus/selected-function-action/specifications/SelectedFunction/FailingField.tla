---- MODULE FailingField ----
\* TLC evaluates the other fields of the record, so this stops.
EXTENDS Integers
VARIABLE x
F == [a |-> [k \in 0..1 |-> \E q \in 0..1 : q <= x], b |-> 1 \div x]
Init == x = 0
Next == F.a[1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
