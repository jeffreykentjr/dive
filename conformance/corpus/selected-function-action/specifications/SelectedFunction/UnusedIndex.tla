---- MODULE UnusedIndex ----
\* The body is undefined at an index that is not applied.
EXTENDS Integers
VARIABLE x
F == [a |-> [k \in 1..2 |-> IF k = 2 THEN 1 \div (k - 2) = 0 ELSE k = k \/ x = x]]
Init == x = 0
Next == F.a[1] /\ x' = 1 - x
Inv == x \in 0..2
====
