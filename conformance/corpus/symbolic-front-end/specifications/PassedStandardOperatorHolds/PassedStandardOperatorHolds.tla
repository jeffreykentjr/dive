---- MODULE PassedStandardOperatorHolds ----
\* The cfg replaces Len, including where WITH names it.
EXTENDS Naturals, Sequences
J == INSTANCE PassedStandardOperatorHoldsGen WITH G <- Len
M1(q) == 7
VARIABLE x
Init == x = <<J!V, Len(<<1>>)>>
Next == x' = x
Inv == x = <<7, 7>>
====
