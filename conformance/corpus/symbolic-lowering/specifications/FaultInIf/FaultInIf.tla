---- MODULE FaultInIf ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == IF x > 0 THEN 2 \div x > 0 ELSE TRUE
====
