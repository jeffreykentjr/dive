---- MODULE NoViol ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Live == <>(x = 1 => 1 \div (x - 1) = 0)
Spec == Init /\ [][Next]_x
====
