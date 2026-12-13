---- MODULE TfpConstFalseStutter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Spec == Init /\ [][Next]_x
P == \E i \in {} : []<>(x = i)
====
