---- MODULE ConfiguredInt ----
\* A value for `Int` is enumerated and tested as the set it names.
EXTENDS Integers
VARIABLE x
TypeOK == x \in 0..5
Init == x = 0
Next == \E y \in Int : x' = y /\ x' \in Int
Inv == x \in Int
====
