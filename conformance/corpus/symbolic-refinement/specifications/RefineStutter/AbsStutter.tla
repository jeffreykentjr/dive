---- MODULE AbsStutter ----
EXTENDS Integers
VARIABLES u, w
AInit == u = 0
ANext == (u' = u + 1 /\ UNCHANGED w) \/ UNCHANGED <<u, w>>
ASpec == AInit /\ [][ANext]_<<u, w>>
====
