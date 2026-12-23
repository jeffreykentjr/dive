---- MODULE ZeroArityOverride ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE x
Limit == 5
Two == 2
Ok == x < Limit
====
