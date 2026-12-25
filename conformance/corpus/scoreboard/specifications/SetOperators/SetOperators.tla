---- MODULE SetOperators ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' \in {z + 1 : z \in {w \in 0..3 : w = x}}
Inv == x # 2
====
