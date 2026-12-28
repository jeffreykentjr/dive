---- MODULE Later ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
\* False on the step from 1 to 2. The state x = 3 has no successor.
Kept == [](x = 1 => [](x = 1))
====
