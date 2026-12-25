---- MODULE ReferencedConstant ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
KL == LET d == y IN TRUE
G == KL /\ (TRUE \/ TRUE)
Next == (G \/ \E k \in {1, 2} : TRUE) /\ x < 2 /\ x' = x + 1 /\ y' = 0
TypeOK == x \in 0..2 /\ y \in 0..1
====
