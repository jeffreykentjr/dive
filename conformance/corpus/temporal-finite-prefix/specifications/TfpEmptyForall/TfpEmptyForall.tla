---- MODULE TfpEmptyForall ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
P == \A i \in 1..0 : []<>(x = i)
====
