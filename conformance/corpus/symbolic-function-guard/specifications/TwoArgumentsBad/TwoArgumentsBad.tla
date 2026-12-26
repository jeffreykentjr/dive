---- MODULE TwoArgumentsBad ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
F[i, j \in 0..1] == i = x \/ j <= x + 1
G == F[y, y]
Next == \/ G /\ x' = (x + 1) % 3 /\ y' = y
        \/ x' = x /\ y' = 1 - y
TypeOK == x \in 0..2 /\ y \in 0..1
Small == x < 2
====
