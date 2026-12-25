---- MODULE ScopedSubstitutionOnNat ----
EXTENDS Naturals
Ones == {1}
CONSTANT K
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x + 2 \notin K
====
