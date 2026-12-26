---- MODULE NamedTwice ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
G == LET d == y IN TRUE \/ TRUE
H == G
Next == H /\ x < 2 /\ x' = x + 1 /\ y' = 0
TypeOK == x \in 0..2 /\ y \in 0..1
====
