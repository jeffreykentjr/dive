---- MODULE ReplacedDefinition ----
EXTENDS Naturals
VARIABLE x
K == FALSE
G == TRUE \/ TRUE
TypeInvariant == x \in 0..2
Init == x = 0
Next == /\ K
        /\ x < 2
        /\ x' = x + 1
====
