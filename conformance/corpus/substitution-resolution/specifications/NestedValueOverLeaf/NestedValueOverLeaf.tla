---- MODULE NestedValueOverLeaf ----
EXTENDS Naturals
INSTANCE NestedValueOverLeafMid WITH J <- 0
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x + Op = 31
====
