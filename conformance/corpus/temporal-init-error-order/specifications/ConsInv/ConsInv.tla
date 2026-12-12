---- MODULE ConsInv ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1, 2}
Next == x < 5 /\ x' = x + 3
Con == x # 2
Inv == x < 4
Live == <>(x = 1 => 1 \div (x - 1) = 0)
Spec == Init /\ [][Next]_x
====
