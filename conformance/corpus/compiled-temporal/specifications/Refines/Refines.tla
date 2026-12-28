---- MODULE Refines ----
EXTENDS Integers
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = x + 1
Early == x < 2 /\ x' = x + 1
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Lazy == Init /\ [][Next]_x /\ WF_x(Early)
High == INSTANCE Counter WITH n <- x, Limit <- 3
Refinement == High!Spec
====
