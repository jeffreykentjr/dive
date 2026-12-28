---- MODULE FcnDomain ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Live == <>([i \in {1} |-> i][x] = 1 /\ x = 0)
Spec == Init /\ [][Next]_x
====
