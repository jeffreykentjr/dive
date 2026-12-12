---- MODULE TwoPropsSame ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
P1 == <>(1 \div x = 0)
P2 == <>(1 \div x = 1)
Spec == Init /\ [][Next]_x
====
