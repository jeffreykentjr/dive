---- MODULE StepBackEdge ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = (x + 1) % 4
Grows == [][x' > x]_x
====
