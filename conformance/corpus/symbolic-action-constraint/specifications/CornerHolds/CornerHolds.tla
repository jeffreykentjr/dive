---- MODULE CornerHolds ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y \in 0..2
TypeOK == x \in 0..1 /\ y \in 0..2
Go == x = 0 /\ x' = 1 /\ UNCHANGED y
Back == x = 1 /\ y = 1 /\ x' = 0 /\ UNCHANGED y
Next == Go \/ Back
Allow == y = 1
====
