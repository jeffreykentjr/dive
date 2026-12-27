---- MODULE ExceptApplied ----
\* TLC ignores the EXCEPT of a function it enumerates as an action and
\* takes the first disjunct. The function is FALSE at 1.
EXTENDS Integers
VARIABLE x
F == [k \in {1, 2} |-> x = x]
Init == x = 0
Next == \/ [F EXCEPT ![1] = FALSE][1] /\ x' = 1 - x
        \/ x' = 1 - x
Inv == x \in 0..2
====
