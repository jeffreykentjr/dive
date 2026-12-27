---- MODULE LetRecord ----
\* A function in a record that LET binds, read as a value first. TLC binds
\* LET without a cache here, so the read does not matter.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (LET r == [a |-> [k \in 0..1 |-> \E q \in 0..1 : q <= x]] IN r.a[1 - x] = TRUE /\ r.a[1 - x]) /\ x' = 1 - x
Inv == x \in 0..2
====
