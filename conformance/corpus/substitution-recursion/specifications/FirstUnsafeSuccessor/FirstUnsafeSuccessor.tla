---- MODULE FirstUnsafeSuccessor ----
\* Op <- Step gives infinitely many successors. TLC stops at x = 3.
EXTENDS Naturals
VARIABLE x
Op(n) == x' = 1
Step(n) == x' = n \/ Op(n + 1)
Init == x = 0
Next == Op(1)
Inv == x < 3
====
