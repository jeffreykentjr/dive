---- MODULE CaseNoArm ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == CASE x = 0 -> TRUE [] x = 1 -> TRUE
====
