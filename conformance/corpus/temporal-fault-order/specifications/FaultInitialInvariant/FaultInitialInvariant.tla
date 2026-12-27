---- MODULE FaultInitialInvariant ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Spec == Init /\ [][Next]_x
Inv == x # 1
P == (x = 0 => 1 \div x = 0) ~> (x = 1)
====
