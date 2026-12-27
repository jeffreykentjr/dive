---- MODULE Undefined ----
EXTENDS Integers
\* The property has no value where x is 0.
VARIABLE x
Init == x = 1
Next == x' = 1 - x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Divides == []<>(1 \div x = 1)
====
