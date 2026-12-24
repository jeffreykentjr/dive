---- MODULE InstanceGeneralViolated ----
EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Up(n) == n + 1
I == INSTANCE Inner WITH count <- x, sum <- x + y, pair <- <<x, y>>,
                         table <- [i \in {1, 2} |-> x + i],
                         Limit <- N + 1, Plus <- +, Step <- Up
TypeOK == x \in 0..3 /\ y \in 0..2
Init == x = 0 /\ y = 0
Next == \/ I!Advance /\ y' = y /\ I!Grows
        \/ y < 2 /\ y' = y + 1 /\ x' = x
Holds == I!Small /\ I!Ahead /\ I!Total <= 4
====
