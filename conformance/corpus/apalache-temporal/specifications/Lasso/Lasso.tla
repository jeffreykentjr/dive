---- MODULE Lasso ----
EXTENDS Integers, Sequences
VARIABLE
  \* @type: Int;
  x

Init == x = 0
Next == x' = (x + 1) % 3
ReachesTwo == <>(x = 2)
StaysZero == <>[](x = 0)
StaysSmall == [](x < 3)
====
