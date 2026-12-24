---- MODULE InstanceLetFrames ----
EXTENDS Naturals
VARIABLE y
I == INSTANCE Inner WITH
  x <- CHOOSE v \in 0..7 : LET Holds(z) == z /\ v = y IN Holds(TRUE),
  Op <- LAMBDA n : LET Add(z) == z + n IN Add(1)
TypeOK == y \in 0..5
Init == y = 0
Next == y < 5 /\ y' = y + 1
Holds == y > 0 => I!Reads(y - 1)
====
