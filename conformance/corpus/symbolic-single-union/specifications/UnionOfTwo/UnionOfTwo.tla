---- MODULE UnionOfTwo ----
\* Every value is in one of two function sets.
EXTENDS Integers
CONSTANT NULL
VARIABLE x
Init == x = [i \in 0..1 |-> NULL]
Next == \E i \in 0..1 : x' = [j \in 0..1 |-> i]
Inv == x \in UNION {[0..1 -> 0..1], [0..1 -> {NULL}]}
Spec == Init /\ [][Next]_x
====
