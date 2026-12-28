---- MODULE Implication ----
EXTENDS Integers
VARIABLES x, y
vars == <<x, y>>
TypeInvariant == x \in 0..1 /\ y \in 0..1
Init == x = 0 /\ y = 0
FlipX == x' = 1 - x /\ UNCHANGED y
FlipY == x = 1 /\ y' = 1 - y /\ UNCHANGED x
Next == FlipX \/ FlipY
Spec == Init /\ [][Next]_vars
Assumes == (WF_vars(FlipX) /\ SF_vars(FlipY)) => []<>(y = 1)
TooWeak == (WF_vars(FlipX) /\ WF_vars(FlipY)) => []<>(y = 1)
====
