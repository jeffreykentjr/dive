---- MODULE SingleUnionBinder ----
\* The functions of UNION {S} as the initial values and the steps.
EXTENDS Integers
CONSTANT NULL
VARIABLE x
Fcns == UNION {[0..1 -> {NULL, 1}]}
Init == x \in Fcns
Next == x' \in Fcns /\ x'[0] # x[0]
Inv == x \in Fcns
Spec == Init /\ [][Next]_x
====
