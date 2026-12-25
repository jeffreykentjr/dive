---- MODULE LocalCopy ----
\* The cfg replaces the root's Len, not the instance's.
EXTENDS Sequences, LocalCopyInner
M(q) == 7
VARIABLE x
Init == x = <<W, Len(<<1>>)>>
Next == x' = x
TypeInvariant == x \in {<<1, 7>>}
Inv == x # <<1, 7>>
====
