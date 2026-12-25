---- MODULE NestedSubstitutionOverLeaf ----
EXTENDS Naturals
INSTANCE NestedSubstitutionOverLeafMid WITH J <- 0
Big == 31
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x + Op = 31
====
