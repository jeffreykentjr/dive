---- MODULE UnboundedInt ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 4 /\ x' = x + 1 /\ y' = y + 2 * x + 1
Square == y = x * x
====
