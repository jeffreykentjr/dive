---- MODULE Union ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' \in {y \in UNION {{0, 1}, {2, 3}} : y = x + 1}
Inv == x # 2
====
