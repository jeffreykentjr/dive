---- MODULE SubscriptViolated ----
\* Mutant of Subscript: only steps that leave x unchanged break the invariant.
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..1 /\ y \in 0..2
Init == x = 0 /\ y = 0
Next == \/ x' = 1 - x /\ y' = 0
        \/ y < 2 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][Next]_x
Below == y < 2
====
