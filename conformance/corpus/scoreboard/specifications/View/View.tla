---- MODULE View ----
EXTENDS Naturals
VARIABLES x, s
TypeInvariant == x \in 0..3 /\ s \in {0, 1}
Init == x = 0 /\ s = 0
Next == x < 3 /\ x' = x + 1 /\ s' \in {0, 1}
Inv == x # 2
V == x
====
