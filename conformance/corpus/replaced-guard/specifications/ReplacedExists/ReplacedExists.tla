---- MODULE ReplacedExists ----
EXTENDS Naturals
VARIABLE x
CONSTANT K
G == \E i \in {1, 2} : TRUE
TypeInvariant == x \in 0..2
Init == x = 0
Next == /\ K
        /\ x < 2
        /\ x' = x + 1
====
