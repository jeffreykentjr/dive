---- MODULE PaintImplies ----
CONSTANTS Colors, A
VARIABLES x, got
TypeInvariant == x \in Colors /\ got \subseteq Colors
Init == x = A /\ got = {}
Next == (x=x => (TRUE \/ TRUE)) /\ UNCHANGED <<x, got>>
====
