---- MODULE IeoTupleErr ----
EXTENDS Integers
VARIABLE s
Init == s \in {<<>>, <<1>>}
Next == UNCHANGED s
Inv == s[1] = 1
====
