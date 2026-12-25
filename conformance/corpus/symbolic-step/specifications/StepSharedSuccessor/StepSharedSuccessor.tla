---- MODULE StepSharedSuccessor ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..3
Init == x = 1 \/ x = 3
Next == \/ x < 2 /\ x' = x + 1
        \/ x > 2 /\ x' = x - 1
        \/ x = 2 /\ x' = 2
Stays == [][x' < 4]_x
Grows == [][x' >= x]_x
====
