---- MODULE ReplacedInImplicationAfter ----
EXTENDS Naturals
VARIABLES x, y
CONSTANT K
G == TRUE \/ TRUE
TypeInvariant == x \in 0..2 /\ y \in 0..0
Init == x = 0 /\ y = 0
Next == /\ x < 2
        /\ x' = x + 1
        /\ y' = y
        /\ x >= 0 => K
====
