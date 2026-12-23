---- MODULE SkolemEmptyFunSet ----
EXTENDS Integers, Sequences
VARIABLE
  \* @type: Int;
  x

\* [{1} -> 1..x] is empty in the first state.
Init == x = 0
Next == \/ x' = x + 1
        \/ \E f \in [{1} -> 1..x] : x' = f[1]
Inv == x < 1
====
