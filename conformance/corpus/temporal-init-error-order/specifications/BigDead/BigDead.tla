---- MODULE BigDead ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..70000
Next == FALSE /\ x' = x
Live == <>(x = 5 => 1 \div (x - 5) = 0)
Spec == Init /\ [][Next]_x
====
