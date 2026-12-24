---- MODULE ActionRejectedState ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..9
Small == x < 9
Init == x = 0
Next == \/ x < 5 /\ x' = x + 1
        \/ x = 2 /\ x' = 9
Allowed == x' < 9
====
