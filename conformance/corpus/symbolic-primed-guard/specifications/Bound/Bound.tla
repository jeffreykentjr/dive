---- MODULE Bound ----
\* A guard on the next state, written as a primed predicate.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Safe == x + y < 5
Either == x < 3 \/ y < 3
Next == x' \in 0..3 /\ y' \in {y, x} /\ Safe' /\ Either'
Low == x + y < 4
\* The conclusion is one test, read once the step is complete.
Implied == x' = (x + 1) % 4 /\ y' \in {y, x} /\ (x' + y' > 2 => y < 2)
====
