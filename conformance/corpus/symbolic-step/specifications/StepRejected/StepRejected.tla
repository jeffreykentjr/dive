---- MODULE StepRejected ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..9
Init == x = 0
Next == \/ x < 5 /\ x' = x + 1
        \/ x < 3 /\ x' = x + 3
Allowed == x' - x <= 1
Small == [][x' - x <= 1]_x
====
