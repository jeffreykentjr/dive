---- MODULE FoldSequence ----
EXTENDS Naturals, Sequences, SequencesExt
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = FoldLeft(LAMBDA a, b : a + b, 1, <<x>>)
Inv == x # 2
====
