---- MODULE Arithmetic ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = ((x + 1) * 2) \div 2 + (x % 1)
Inv == x # 2
====
