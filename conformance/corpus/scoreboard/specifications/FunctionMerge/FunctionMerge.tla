---- MODULE FunctionMerge ----
EXTENDS Naturals, TLC
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = ((x :> x + 1) @@ (4 :> 0))[x]
Inv == x # 2
====
