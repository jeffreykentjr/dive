---- MODULE ConsOnly ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..3
Next == x = 3 /\ x' = x
Con == x <= 0
Live == <>(1 \div x = 0)
Spec == Init /\ [][Next]_x
====
