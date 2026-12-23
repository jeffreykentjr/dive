---- MODULE IntegersNegative ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in -1..3
Init == x = -1
Next == x < 3 /\ x' = x + 1
Inv == x # 2
====
