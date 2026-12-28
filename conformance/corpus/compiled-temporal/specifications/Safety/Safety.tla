---- MODULE Safety ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Low == x < 2
Arrives == <>(x = 3)
====
