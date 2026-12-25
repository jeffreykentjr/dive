---- MODULE OverrideGuard ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Allowed == x < 2
Init == x = 0
Next == Allowed /\ x' = x + 1
Inv == x < 4
====
