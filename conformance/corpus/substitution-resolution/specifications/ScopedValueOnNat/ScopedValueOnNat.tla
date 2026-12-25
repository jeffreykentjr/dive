---- MODULE ScopedValueOnNat ----
EXTENDS Naturals
CONSTANT K
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x + 2 \notin K
====
