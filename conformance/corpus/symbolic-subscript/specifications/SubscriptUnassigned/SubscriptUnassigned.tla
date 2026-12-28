---- MODULE SubscriptUnassigned ----
\* One disjunct of Next leaves the warned variable y unassigned.
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..1 /\ y \in 0..2
Init == x = 0 /\ y = 0
Next == \/ x' = 1 - x
        \/ y < 2 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][Next]_x
====
