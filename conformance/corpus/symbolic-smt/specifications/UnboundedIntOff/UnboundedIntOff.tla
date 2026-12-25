---- MODULE UnboundedIntOff ----
\* Mutant of UnboundedInt: The running square is off by one per step.
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 4 /\ x' = x + 1 /\ y' = y + 2 * x + 2
Square == y = x * x
====
