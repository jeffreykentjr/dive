---- MODULE InstanceRootValue ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE x
INSTANCE Base
Ok == Below(x)
====
