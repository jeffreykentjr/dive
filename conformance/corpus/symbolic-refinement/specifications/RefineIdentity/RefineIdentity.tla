---- MODULE RefineIdentity ----
EXTENDS Integers
VARIABLE x
Half == IF x > 3 THEN 2 ELSE IF x > 1 THEN 1 ELSE 0
Init == x = 0
Next == x < 5 /\ x' = x + 1
TypeOK == x \in 0..9
High == x = 0 /\ [][x' = x + 1 \/ x' = x + 2]_x
====
