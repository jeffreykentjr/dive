---- MODULE InstanceBinders ----
EXTENDS Naturals
VARIABLE y
I == INSTANCE Inner WITH x <- CHOOSE v \in 0..7 : v = y, Op <- LAMBDA n : n + 1
TypeOK == y \in 0..5
Init == y = 0
Next == y < 5 /\ y' = y + 1
Holds == y > 0 => I!Reads(y - 1)
====
