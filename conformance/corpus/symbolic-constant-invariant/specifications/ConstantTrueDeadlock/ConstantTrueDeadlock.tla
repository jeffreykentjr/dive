---- MODULE ConstantTrueDeadlock ----
\* Only a constant invariant, and a deadlock.
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..1
Inv == 1 = 1
Init == x = 0
Next == x < 1 /\ x' = x + 1
====
