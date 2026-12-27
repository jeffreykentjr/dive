---- MODULE IfRecord ----
\* A function in the record an IF chooses.
EXTENDS Integers
VARIABLE x
F == IF x = 0 THEN [a |-> [k \in 0..1 |-> \E q \in 0..1 : q <= x]] ELSE [a |-> [k \in 0..1 |-> x = k \/ x = 1]]
Init == x = 0
Next == F.a[1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
