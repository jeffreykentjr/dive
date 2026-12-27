---- MODULE Prefix ----
EXTENDS Integers
\* Without fairness, a finite prefix already violates Once: TLC exits 12.
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Once == [](x = 1 => [](x = 1))
Any == [](x = 1 => [](x < 3))
====
