---- MODULE FaultAssumption ----
EXTENDS Naturals
VARIABLE x
ASSUME 1 = 2
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
P == (1 \div 0 = 0) => <>(x = 1)
====
