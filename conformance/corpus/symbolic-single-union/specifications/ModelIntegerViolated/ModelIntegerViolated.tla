---- MODULE ModelIntegerViolated ----
\* The initial model value is no natural number.
EXTENDS Integers
CONSTANT NULL
VARIABLE x
Init == x = NULL
Next == \E v \in {-1, 0, 1} : x' = v
Inv == x \in Nat
Spec == Init /\ [][Next]_x
====
