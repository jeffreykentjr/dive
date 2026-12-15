---- MODULE InvariantReadsDropped ----
\* The invariant Inv reads c, which DropC drops. Concretely c cycles 0, 1, 2
\* and c = 2 violates Inv; under DropC the search keeps only the states with
\* c = 0 and c = 1, and TLC reports success.
EXTENDS Naturals
VARIABLES x, c, z, w
vars == <<x, c, z, w>>
Init == x = 0 /\ c = 0 /\ z = 0 /\ w = 0
Next == /\ x' = 1 - x
        /\ c' = (c + 1) % 3
        /\ z' = 1 - z /\ w' = 1 - w
Spec == Init /\ [][Next]_vars
Inv == c # 2
DropC == <<x, z>>
DropW == <<x, c, z>>
====
