---- MODULE FaultInvariant ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Spec == Init /\ [][Next]_x
Inv == x < 2
P == []<>(x = 0 => 1 \div x = 0)
====
