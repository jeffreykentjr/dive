---- MODULE Constant ----
\* Control: TLC computes a constant definition at start-up, so its entry is
\* one Boolean.
EXTENDS Integers
VARIABLE x
F == [a |-> [k \in 0..1 |-> k = k \/ k < 2]]
Init == x = 0
Next == F.a[1 - x] /\ x' = 1 - x
Inv == x \in 0..2
====
