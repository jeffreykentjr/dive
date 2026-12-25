---- MODULE AssumeFault ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
ASSUME 1 \div 0 = 1
Init == x = 0
Next == x' = x
Inv == x = 0
====
