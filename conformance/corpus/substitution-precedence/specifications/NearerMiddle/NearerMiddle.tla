---- MODULE NearerMiddle ----
EXTENDS Naturals
INSTANCE NearerMid WITH J <- 0
VARIABLE x
\* NearerMid's copy of D is nearer to this module's than the original is.
Init == x \in 1..UseMid
Next == UNCHANGED x
====
