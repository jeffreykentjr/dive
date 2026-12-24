---- MODULE Assert ----
EXTENDS Naturals, TLC
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = IF Assert(x < 4, "range") THEN x + 1 ELSE 0
Inv == x # 2
====
