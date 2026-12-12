---- MODULE NonBool ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Live == <>(IF x = 1 THEN x ELSE TRUE)
Spec == Init /\ [][Next]_x
====
