---- MODULE CaseActionNoArm ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ CASE x = 0 -> TRUE /\ x' = x + 1
Inv == x < 9
====
