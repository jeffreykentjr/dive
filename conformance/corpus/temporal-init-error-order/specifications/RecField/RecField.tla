---- MODULE RecField ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Live == <>([a |-> x].b = 1)
Spec == Init /\ [][Next]_x
====
