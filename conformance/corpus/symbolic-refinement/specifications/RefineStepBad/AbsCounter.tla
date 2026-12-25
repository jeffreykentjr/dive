---- MODULE AbsCounter ----
EXTENDS Integers
CONSTANT Limit
VARIABLE v
Step == 1
AInit == v = 0
ANext == v < Limit /\ v' = v + Step
ASpec == AInit /\ [][ANext]_v
====
