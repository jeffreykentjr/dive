---- MODULE Sequence ----
EXTENDS Naturals, Sequences
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Head(Append(<<>>, x + 1)) + Len(Tail(<<x>>))
Inv == x # 2
====
