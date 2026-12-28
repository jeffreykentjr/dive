---- MODULE SingleUnionViolated ----
\* A model value is not an integer.
EXTENDS Integers
CONSTANT NULL
VARIABLE x
Init == x = [slots |-> [i \in 0..1 |-> NULL], readers |-> [i \in 0..1 |-> {}]]
Next == \/ \E i \in 0..1, v \in -1..1 : x' = [x EXCEPT !.slots[i] = v]
        \/ \E i \in 0..1 : x' = [x EXCEPT !.readers[i] = {"a", "b"} \ x.readers[i]]
Inv == x \in [slots: UNION {[0..1 -> Int]}, readers: UNION {[0..1 -> SUBSET {"a", "b"}]}]
Spec == Init /\ [][Next]_x
====
