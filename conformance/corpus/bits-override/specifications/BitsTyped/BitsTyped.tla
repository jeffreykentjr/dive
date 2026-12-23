---- MODULE BitsTyped ----
\* Probe: a passing search with a finite type invariant, whose successors
\* come from the Java override.
EXTENDS Integers, Bits
VARIABLE x
TypeOK == x \in -8..7
Init == x \in {-6, -1, 0, 5}
Next == x' = (x & 7) - 3
Inv == /\ (x & (-1)) = x
       /\ (x & 7) \in 0..7
       /\ And(x, -3, -1, 2) = x - (x & 2)
====
