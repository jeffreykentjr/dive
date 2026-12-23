---- MODULE ScopedValue ----
EXTENDS Naturals, Base
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE x
Ok == Below(x)
====
