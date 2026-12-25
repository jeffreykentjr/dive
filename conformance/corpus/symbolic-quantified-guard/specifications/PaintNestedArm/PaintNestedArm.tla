---- MODULE PaintNestedArm ----
CONSTANTS Colors, A
VARIABLES x, got
TypeInvariant == x \in Colors /\ got \subseteq Colors
Init == x = A /\ got = {}
Next == (x = A \/ (TRUE /\ (TRUE \/ TRUE))) /\ UNCHANGED <<x, got>>
====
