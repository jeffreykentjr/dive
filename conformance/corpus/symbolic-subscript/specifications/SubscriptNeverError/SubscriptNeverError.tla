---- MODULE SubscriptNeverError ----
\* Early cannot be evaluated on the initial state, which is reported before Never.
EXTENDS Integers
VARIABLES x, y
TypeOK == x \in 0..1 /\ y \in 0..2
Init == x = 0 /\ y = 0
Next == \/ x' = 1 - x /\ y' = 0
        \/ y < 2 /\ y' = y + 1 /\ x' = x
Spec == Init /\ [][Next]_x
Early == <>(1 \div x = 1)
Never == ~<>TRUE
====
