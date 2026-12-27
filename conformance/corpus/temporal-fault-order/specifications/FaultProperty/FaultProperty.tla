---- MODULE FaultProperty ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Spec == Init /\ [][Next]_x
P == []<>(x = 1 => 1 \div (x - 1) = 0)
V == <>(x = 5)
====
