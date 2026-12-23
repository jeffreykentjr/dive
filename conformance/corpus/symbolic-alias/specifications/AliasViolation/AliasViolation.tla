---- MODULE AliasViolation ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Small == x <= 2
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE 0
Shown == [doubled |-> 2 * x]
====
