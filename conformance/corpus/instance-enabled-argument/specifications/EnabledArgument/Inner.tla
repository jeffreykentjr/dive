---- MODULE Inner ----
EXTENDS Naturals
VARIABLE v
Can(A) == ENABLED (v' = 0 /\ A)
Passed == Can(v' = 1)
Both(p) == ENABLED (p' = 0 /\ v' = 1)
Named == Both(v)
Direct == ENABLED (v' = 0 /\ v' = 1)
====
