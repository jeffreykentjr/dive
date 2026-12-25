---- MODULE UnfairCounter ----
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..2
Init == x = 0
Next == x' = (x + 1) % 3
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Unfair == Init /\ [][Next]_x
Reaches == <>(x = 2)
====
