---- MODULE StepReachableOnly ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..7
Init == x = 0
Next == x' = (x + 2) % 8
Even == [][x' % 2 = 0]_x
====
