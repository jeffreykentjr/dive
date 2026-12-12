---- MODULE TwoProps ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
P0 == <>(x = 0 => 1 \div x = 0)
P1 == <>(x = 1 => 1 \div (x - 1) = 0)
Spec == Init /\ [][Next]_x
====
