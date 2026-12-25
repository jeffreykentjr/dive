---- MODULE SeqOfSet ----
EXTENDS Naturals, Sequences
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = IF <<x>> \in Seq(0..3) THEN x + 1 ELSE 0
Inv == x # 2
====
