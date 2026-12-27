---- MODULE Settles ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Up == x < 3 /\ x' = x + 1
Back == x = 2 /\ x' = 1
Spec == Init /\ [][Up]_x /\ WF_x(Up)
Loose == Init /\ [][Up \/ Back]_x /\ WF_x(Up)
Stays == <>[](x = 3)
====
