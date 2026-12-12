---- MODULE ConsDead ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1, 2}
Next == FALSE /\ x' = x
Con == x # 2
Live == <>(x = 1 => 1 \div (x - 1) = 0)
Spec == Init /\ [][Next]_x
====
