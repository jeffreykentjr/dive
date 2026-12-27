---- MODULE Assigns ----
\* The body assigns: TLC runs it as an action.
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == [a |-> [k \in {1, 2} |-> x' \in {0, k}]].a[1]
Inv == x \in 0..2
====
