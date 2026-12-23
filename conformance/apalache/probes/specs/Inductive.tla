---- MODULE Inductive ----
EXTENDS Integers, Sequences
VARIABLE
  \* @type: Int;
  x

Init == x = 0
Next == x' = IF x < 5 THEN x + 1 ELSE 0
IndInv == x \in 0..5
IndInit == IndInv
Safe == x <= 5
TooWeak == x <= 3
WeakInit == x \in -10..3
====
