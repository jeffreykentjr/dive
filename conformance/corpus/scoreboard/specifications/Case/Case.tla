---- MODULE Case ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = CASE x = 0 -> 1 [] x = 1 -> 2 [] OTHER -> 3
Inv == x # 2
====
