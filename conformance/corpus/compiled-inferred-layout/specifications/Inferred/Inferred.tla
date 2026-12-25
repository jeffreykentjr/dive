---- MODULE Inferred ----
EXTENDS Naturals
VARIABLES x, y

TypeInvariant == x \in Nat /\ y \in {0, 1}

Init == x = 0 /\ y = 0

Next == \/ x < 3 /\ x' = x + 1 /\ y' = y
        \/ x = 3 /\ x' = 0 /\ y' = 1 - y

Stop == x < 2 /\ x' = x + 1 /\ y' = y

Bounded == x <= 3

Below == x < 3
====
