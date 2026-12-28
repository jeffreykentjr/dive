---- MODULE SubscriptLive ----
\* y can return to 0 before it reaches 2, so Full fails on a fair behavior.
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..1 /\ y \in 0..2
Init == x = 0 /\ y = 0
Next == \/ x' = 1 - x /\ y' = 0
        \/ y < 2 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][Next]_x /\ WF_y(y < 2 /\ y' = y + 1 /\ x' = x)
Full == []<>(y = 2)
====
