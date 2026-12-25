---- MODULE NestedValue ----
EXTENDS Naturals
INSTANCE NestedValueMid WITH J <- 0
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x + Op = 31
====
