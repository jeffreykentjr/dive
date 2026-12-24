---- MODULE Domain ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x \in DOMAIN [i \in 0..3 |-> 0] /\ x' = x + 1
Inv == x # 2
====
