---- MODULE TfpSecondLevel ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \in {0, 1, 2}
Spec == Init /\ [][Next]_x
P == [](x = 1 => [](x = 0 => [](x = 2)))
\* A second property, which holds.
Q == x = x ~> x = x
====
