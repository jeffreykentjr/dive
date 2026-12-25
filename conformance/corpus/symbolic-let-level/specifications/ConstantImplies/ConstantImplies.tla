---- MODULE ConstantImplies ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
G == LET d == x IN TRUE => (FALSE \/ FALSE)
Next == (IF x = 0 THEN G ELSE TRUE) /\ x < 2 /\ x' = x + 1 /\ y' = 0
TypeOK == x \in 0..2 /\ y \in 0..1
====
