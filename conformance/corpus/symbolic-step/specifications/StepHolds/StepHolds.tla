---- MODULE StepHolds ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
TypeOK == x \in 0..3 /\ y \in BOOLEAN
Init == x = 0 /\ y = FALSE
Next == \/ x' = (x + 1) % 4 /\ y' = y
        \/ y' = ~y /\ x' = x
Counts == [][y' = y => x' = (x + 1) % 4]_vars
Flips == [][y' = ~y]_y
Bounded == [](x <= 3)
====
