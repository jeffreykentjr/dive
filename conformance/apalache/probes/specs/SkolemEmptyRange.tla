---- MODULE SkolemEmptyRange ----
EXTENDS Integers, Sequences
VARIABLE
  \* @type: Int;
  x

\* The range 1..x is empty in the first state; apalache 0.63.0 loses every
\* execution through that state and misses the violation.
Init == x = 0
Next == \/ x' = x + 1
        \/ \E i \in 1..x : x' = i
Inv == x < 1
====
