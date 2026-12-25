---- MODULE Subset ----
EXTENDS Naturals, FiniteSets
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ \E S \in SUBSET {x + 1} : S # {} /\ x' \in S
Inv == x # 2
====
