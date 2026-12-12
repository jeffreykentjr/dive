---- MODULE LeadsTo ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == FALSE /\ x' = x
Live == (1 \div x = 1) ~> (x = 1)
Spec == Init /\ [][Next]_x
====
