---- MODULE Lambda ----
EXTENDS Naturals
VARIABLE x
Apply(Op(_), v) == Op(v)
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Apply(LAMBDA n : n + 1, x)
Inv == x # 2
====
