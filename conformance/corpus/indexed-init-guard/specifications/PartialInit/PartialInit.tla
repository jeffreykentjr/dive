---- MODULE PartialInit ----
EXTENDS Integers
VARIABLE x
CONSTANT g
f == [i \in 0..1 |-> 1 \div i = 1]
Before == g[1] /\ x = 1
After == x = 1 /\ g[1]
Direct == f[1] /\ x = 1
Test == (g[1] = TRUE) /\ x = 1
Next == UNCHANGED x
====
