---- MODULE InlineNextExists ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
Spec == x = 0 /\ [][\E k \in {1} : x < 2 /\ x' = x + k]_x
Inv == x < 2
====
