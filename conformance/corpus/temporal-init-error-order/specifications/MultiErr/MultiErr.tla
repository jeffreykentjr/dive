---- MODULE MultiErr ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1, 2}
Next == x' = x
Live == <>(x < 2 => 1 \div (x - x) = 0)
Spec == Init /\ [][Next]_x
====
