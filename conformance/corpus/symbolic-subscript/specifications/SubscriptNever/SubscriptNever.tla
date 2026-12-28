---- MODULE SubscriptNever ----
\* No behavior satisfies Never, which is reported before the deeper violation of Below.
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..1 /\ y \in 0..2
Init == x = 0 /\ y = 0
Next == \/ x' = 1 - x /\ y' = 0
        \/ y < 2 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][Next]_x
Below == y < 2
Never == ~<>TRUE
====
