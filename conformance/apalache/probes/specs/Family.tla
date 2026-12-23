---- MODULE Family ----
EXTENDS Integers, Sequences
CONSTANT
  \* @type: Int;
  N
VARIABLE
  \* @type: Int;
  x

ConstInit == N \in 1..4
Init == x = 0
Next == x' = IF x < N THEN x + 1 ELSE x
Inv == x < 3
====
