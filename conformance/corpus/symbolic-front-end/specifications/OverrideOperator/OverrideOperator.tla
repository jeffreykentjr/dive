---- MODULE OverrideOperator ----
EXTENDS Naturals
VARIABLE x
Limit == 100
Step(n) == n + 50
MCLimit == 3
MCStep(n) == n + 1
TypeOK == x \in 0..3
Init == x = 0
Next == x' = IF x < Limit THEN Step(x) ELSE 0
====
