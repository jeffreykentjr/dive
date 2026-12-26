---- MODULE ReplacedInWalkedBody ----
EXTENDS Naturals
VARIABLE x
CONSTANT H
G == TRUE \/ TRUE
TypeInvariant == x \in 0..2
Init == x = 0
Next == /\ x >= 0 /\ H
        /\ x < 2
        /\ x' = x + 1
====
