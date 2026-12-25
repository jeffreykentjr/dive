---- MODULE Quantifier ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = IF \A i \in 0..x : \E j \in 1..4 : j = i + 1 THEN x + 1 ELSE 0
Inv == x # 2
====
