---- MODULE Bounded ----
(* CONSTRAINT under the compiled search: a state that fails it is generated *)
(* and has its invariants checked, and is neither counted nor expanded.    *)
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..5
Below2 == x < 2
Above0 == x > 0
Not2 == x # 2
Not0 == x # 0
Init == x = 0
Next == x < 5 /\ x' = x + 1
====
