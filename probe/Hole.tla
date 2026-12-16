---- MODULE Hole ----
EXTENDS Integers
VARIABLES v, w
Init == v = 0 /\ w = 0
Next == w = 0 /\ v' = [a |-> {1, TRUE}] /\ w' = 1
Spec == Init /\ [][Next]_w
Inv == w = 0
Live == <>(w = 2)
====
