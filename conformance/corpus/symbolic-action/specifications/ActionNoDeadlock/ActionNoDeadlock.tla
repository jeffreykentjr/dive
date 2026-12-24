---- MODULE ActionNoDeadlock ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..9
Small == x <= 5
Init == x = 0
Next == \/ x < 5 /\ x' = x + 1
Allowed == x' <= 2
====
