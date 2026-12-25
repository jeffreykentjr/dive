---- MODULE FaultInCase ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == CASE x > 0 -> 2 \div x > 0 [] x = 0 -> TRUE
====
