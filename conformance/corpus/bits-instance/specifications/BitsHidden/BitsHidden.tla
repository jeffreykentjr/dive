---- MODULE BitsHidden ----
EXTENDS Naturals, Holder
VARIABLE x
TypeInvariant == x \in 0..1
Init == x = 0
Next == x' = 1 - x
Inv == Use(x) = 99
====
