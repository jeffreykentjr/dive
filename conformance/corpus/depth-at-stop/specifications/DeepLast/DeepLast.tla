---- MODULE DeepLast ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in {0, 1, 10}
Init == x \in {0, 10}
Next == x = 0 /\ x' = 1
====
