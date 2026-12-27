---- MODULE CaseRecord ----
\* A function a CASE chooses.
EXTENDS Integers
VARIABLE x
F == CASE x = 0 -> [k \in 0..1 |-> \E q \in 0..1 : q <= x] [] OTHER -> [k \in 0..1 |-> x = k \/ x = 1]
Init == x = 0
Next == F[1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
