---- MODULE ConstantInt ----
EXTENDS Integers
CONSTANT K
VARIABLE x
Init == x = 0
Next == UNCHANGED x
\* K is the standard set, although uses of Int read the value of the cfg.
Inv == x + 2 \notin K /\ x + 2 \notin Int
====
