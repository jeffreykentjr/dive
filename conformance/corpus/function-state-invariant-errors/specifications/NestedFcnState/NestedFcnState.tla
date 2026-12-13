---- MODULE NestedFcnState ----
\* An invariant applies a nested function-valued state variable outside its
\* inner domain while the outer function changes (#1769).
EXTENDS Naturals
VARIABLES x, g
Init == x = 0 /\ g = [i \in 0..1 |-> [j \in 0..1 |-> i]]
Next == x' = (x + 1) % 4 /\ g' = [g EXCEPT ![x % 2][x % 2] = 1 - @]
Small == g[x % 2][x] \in 0..1
====
