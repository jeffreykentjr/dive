---- MODULE UnusedOr ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
G == LET d == y + 1 IN TRUE \/ TRUE
Next == G /\ x' = (x + 1) % 3 /\ y' = y
TypeOK == x \in 0..2 /\ y \in 0..2
====
