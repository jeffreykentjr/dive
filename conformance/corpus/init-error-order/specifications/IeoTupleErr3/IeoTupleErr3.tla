---- MODULE IeoTupleErr3 ----
EXTENDS Integers
VARIABLE s
Init == s \in {<<1>>, <<>>, <<2>>}
Next == UNCHANGED s
Inv == s[1] # 99
====
