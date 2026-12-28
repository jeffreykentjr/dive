---- MODULE SingleUnionFinite ----
\* A negative slot is outside the finite union.
EXTENDS Integers
CONSTANT NULL
VARIABLE x
Init == x = [slots |-> [i \in 0..1 |-> NULL], readers |-> [i \in 0..1 |-> {}]]
Next == \/ \E i \in 0..1, v \in -1..1 : x' = [x EXCEPT !.slots[i] = v]
        \/ \E i \in 0..1 : x' = [x EXCEPT !.readers[i] = {"a", "b"} \ x.readers[i]]
Inv == x.slots \in UNION {[0..1 -> 0..1 \union {NULL}]}
Spec == Init /\ [][Next]_x
====
