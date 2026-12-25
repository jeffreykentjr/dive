---- MODULE StepInvariantFirst ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = x + 1
NotTwo == x # 2
Avoids == [][x' # 2]_x
====
