---- MODULE Assume ----
EXTENDS Naturals
VARIABLE x
ASSUME 1 \in Nat
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x # 2
====
