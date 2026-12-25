---- MODULE NamedCopyWith ----
\* The cfg replaces the root's Len, not the instance's.
EXTENDS Sequences
L == INSTANCE Sequences
J == INSTANCE NamedCopyWithGen WITH G <- L!Len
K == INSTANCE NamedCopyWithGen WITH G <- Len
M(q) == 7
VARIABLE x
Init == x = <<J!V, K!V>>
Next == x' = x
TypeInvariant == x \in {<<1, 7>>}
Inv == x # <<1, 7>>
====
