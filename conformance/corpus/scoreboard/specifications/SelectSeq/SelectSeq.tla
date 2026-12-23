---- MODULE SelectSeq ----
EXTENDS Naturals, Sequences
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Len(SelectSeq(<<1>>, LAMBDA e : e = 1)) + x
Inv == x # 2
====
