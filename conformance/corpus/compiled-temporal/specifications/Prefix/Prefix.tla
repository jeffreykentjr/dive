---- MODULE Prefix ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..9
Init == x = 0
Next == x' = IF x < 9 THEN x + 1 ELSE 5
Spec == Init /\ [][Next]_x
Late == [](x = 5 => [](x >= 5))
Early == [](x = 5 => [](x >= 6))
====
