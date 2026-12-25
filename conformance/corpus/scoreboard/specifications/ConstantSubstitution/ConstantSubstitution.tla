---- MODULE ConstantSubstitution ----
EXTENDS Naturals
CONSTANT C
VARIABLE x
MC == 1
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = x + C
Inv == x # 2
====
