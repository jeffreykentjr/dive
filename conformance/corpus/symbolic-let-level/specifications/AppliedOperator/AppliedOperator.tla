---- MODULE AppliedOperator ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
F(a) == LET d == y IN TRUE \/ TRUE
G == F(1)
Next == G /\ x < 2 /\ x' = x + 1 /\ y' = 0
TypeOK == x \in 0..2 /\ y \in 0..1
====
