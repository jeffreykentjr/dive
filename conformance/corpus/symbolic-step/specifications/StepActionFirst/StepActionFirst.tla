---- MODULE StepActionFirst ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..2
NotTwo == x # 2
Init == x = 0
Next == \/ x = 0 /\ x' = 1
        \/ x = 0 /\ x' = 2
Small == [][x' # 1]_x
====
