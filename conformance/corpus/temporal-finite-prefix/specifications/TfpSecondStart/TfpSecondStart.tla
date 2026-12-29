---- MODULE TfpSecondStart ----
EXTENDS Integers
VARIABLE x
Init == x = -1
Next == x' \in {0, 1}
Spec == Init /\ [][Next]_x
P == [](x = 1 => [](x = 0 => [](x = 0)))
\* A second property, which holds.
Q == x = x ~> x = x
====
