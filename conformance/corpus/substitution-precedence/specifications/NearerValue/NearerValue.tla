---- MODULE NearerValue ----
EXTENDS Naturals
LOCAL INSTANCE NearerLeaf WITH K <- 0
VARIABLE x
\* The value is on this module's copy of D, the substitution on the original.
Init == x \in 1..D
Next == UNCHANGED x
====
