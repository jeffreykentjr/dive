---- MODULE Counter ----
EXTENDS Integers, Sequences
VARIABLE
  \* @type: Int;
  x

Init == x = 0
Next == x' = x + 1
Small == x < 3
NonNegative == x >= 0
Smaller == x < 5
====
