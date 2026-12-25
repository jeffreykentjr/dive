---- MODULE NamedCopy ----
\* The cfg replaces the root's Len, not the instance's.
EXTENDS Sequences
L == INSTANCE Sequences
M(q) == 7
VARIABLE x
Init == x = <<L!Len(<<1>>), Len(<<1>>)>>
Next == x' = x
TypeInvariant == x \in {<<1, 7>>}
Inv == x # <<1, 7>>
====
