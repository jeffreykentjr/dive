---- MODULE OverrideBoolean ----
EXTENDS Naturals
VARIABLE x
Small(n) == n < 2
TypeOK == x \in 0..3
Kept == Small(x)
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE x
====
