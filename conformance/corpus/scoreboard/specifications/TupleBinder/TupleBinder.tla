---- MODULE TupleBinder ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' \in {b : <<a, b>> \in {<<x, x + 1>>}}
Inv == x # 2
====
