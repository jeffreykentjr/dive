---- MODULE OverrideAction ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Allowed(v) == v < 2
Init == x = 0
Next == Allowed(x) /\ x' = x + 1
Inv == x < 4
====
