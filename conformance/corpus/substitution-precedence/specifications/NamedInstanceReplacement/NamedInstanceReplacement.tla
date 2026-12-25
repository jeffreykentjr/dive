---- MODULE NamedInstanceReplacement ----
\* The cfg replaces the root's Nat, not the one of the named instance.
EXTENDS Naturals
I == INSTANCE Naturals
Mine == {0, 1}
VARIABLE x
Init == x = 3
Next == x' = x
Inv == x \notin I!Nat
====
