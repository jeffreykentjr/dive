---- MODULE SuccessorDepends ----
\* The two initial states form one DropC class, and their successors lie in
\* different classes: x' is computed from c, which DropC drops. TLC expands
\* only c = 0, which reaches x = 2, and misses that c = 1 never moves x.
EXTENDS Naturals
CONSTANT Starts
VARIABLES x, c, z, w
vars == <<x, c, z, w>>
Init == x = 0 /\ c \in Starts /\ z = 0 /\ w = 0
Next == /\ x' = (IF x = 2 THEN 2 ELSE x + 1 - c)
        /\ c' = c
        /\ z' = 1 - z /\ w' = 1 - w
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Prop == <>(x = 2)
DropC == <<x, z>>
DropW == <<x, c, z>>
====
