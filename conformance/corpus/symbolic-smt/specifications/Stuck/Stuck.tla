---- MODULE Stuck ----
\* Mutant of a counter that wraps: it stops at 3, so TLC reports a deadlock
\* that induction on the invariant alone would miss.
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
