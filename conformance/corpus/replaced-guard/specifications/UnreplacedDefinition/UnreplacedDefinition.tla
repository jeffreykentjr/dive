---- MODULE UnreplacedDefinition ----
EXTENDS Naturals
VARIABLE x
G == TRUE \/ TRUE
TypeInvariant == x \in 0..2
Init == x = 0
Next == /\ G
        /\ x < 2
        /\ x' = x + 1
====
