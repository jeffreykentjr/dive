---- MODULE Inner ----
EXTENDS Naturals
VARIABLE v
Can(A) == ENABLED (v' = 0 /\ A)
Passed == Can(v' = 1)
Direct == ENABLED (v' = 0 /\ v' = 1)
====
