---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in Nat /\ x <= 5
Init == x = 0
Next == x' = IF x < 5 THEN x + 1 ELSE 0
====
