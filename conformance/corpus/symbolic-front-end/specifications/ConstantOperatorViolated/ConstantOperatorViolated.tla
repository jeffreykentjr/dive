---- MODULE ConstantOperatorViolated ----
EXTENDS Naturals
CONSTANTS Step(_), Join(_, _)
VARIABLE x
Twice(F(_), v) == F(F(v))
MCStep(n) == n + 1
MCJoin(a, b) == IF a > b THEN a ELSE b
TypeOK == x \in 0..6
Safe == x \in 0..3
Init == x = 0
Next == x < 4 /\ x' = Join(Twice(Step, x), x + 1)
====
