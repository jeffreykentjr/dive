---- MODULE ErrFirst ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Live == <>(x = 0 => 1 \div x = 0)
Spec == Init /\ [][Next]_x
====
