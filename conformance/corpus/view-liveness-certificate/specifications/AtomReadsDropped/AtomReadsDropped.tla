---- MODULE AtomReadsDropped ----
\* The temporal atom c = 2 reads c, which DropC drops. Concretely c reaches 2;
\* the class representatives under DropC show only c = 0 and c = 1, so TLC
\* reports a violation that the full graph does not have.
EXTENDS Naturals
VARIABLES x, c, z, w
vars == <<x, c, z, w>>
Init == x = 0 /\ c = 0 /\ z = 0 /\ w = 0
Next == /\ x' = 1 - x
        /\ c' = (IF c < 2 THEN c + 1 ELSE 2)
        /\ z' = 1 - z /\ w' = 1 - w
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Prop == <>(c = 2)
DropC == <<x, z>>
DropW == <<x, c, z>>
====
