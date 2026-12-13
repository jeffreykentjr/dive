---- MODULE TfpConstFalseInits ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..2
Next == x' = (x + 1) % 4
Spec == Init /\ [][Next]_x
P == \E i \in {} : []TRUE
====
