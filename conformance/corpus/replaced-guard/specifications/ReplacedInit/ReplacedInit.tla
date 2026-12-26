---- MODULE ReplacedInit ----
EXTENDS Naturals
VARIABLE x
CONSTANT K
G == TRUE \/ TRUE
TypeInvariant == x \in 0..2
Init == K /\ x = 0
Next == /\ TRUE
        /\ x < 2
        /\ x' = x + 1
====
