---- MODULE FaultDeadlock ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Spec == Init /\ [][Next]_x
P == []<>(x = 0 => 1 \div x = 0)
====
