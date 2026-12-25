---- MODULE OperatorOverride ----
EXTENDS Naturals
VARIABLE x
Step(n) == n
MCStep(n) == n + 1
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Step(x)
Inv == x # 2
====
