---- MODULE IeoScalarApply ----
EXTENDS Integers
VARIABLE s
Init == s \in {1, 0, 2}
Next == UNCHANGED s
Inv == <<1>>[s] = 1
====
