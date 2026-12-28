---- MODULE Names ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..2
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_x
One == <>(x = 1)
Two == <>(x = 2)
Rest == <>[](x \in 0..2)
Order == x = 1 ~> x = 2
====
