---- MODULE StateSequenceGrowing ----
EXTENDS Naturals, Sequences
VARIABLES x, s
TypeInvariant == x \in 0..3 /\ s \in Seq(0..3)
Init == x = 0 /\ s = <<>>
Next == x < 3 /\ x' = x + 1 /\ s' = Append(s, x)
Inv == x # 2
====
