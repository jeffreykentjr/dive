---- MODULE DeadOther ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x = 1 /\ x' = 1
Live == <>(x = 1 => 1 \div (x - 1) = 0)
Spec == Init /\ [][Next]_x
====
