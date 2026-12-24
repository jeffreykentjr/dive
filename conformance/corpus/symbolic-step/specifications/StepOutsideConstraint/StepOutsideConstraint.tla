---- MODULE StepOutsideConstraint ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..4
Init == x = 0
Next == x < 4 /\ x' = x + 1
Low == x <= 2
Below == [][x' <= 2]_x
====
