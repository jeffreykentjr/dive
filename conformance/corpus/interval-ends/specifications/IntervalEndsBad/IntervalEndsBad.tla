---- MODULE IntervalEndsBad ----
EXTENDS Integers, FiniteSets
VARIABLE x
\* An interval fact that fails once x passes 3 (issue 1761).
Init == x = 0
Next == x < 9 /\ x' = x + 1
Inv == (0..x) \subseteq (0..3) /\ Cardinality(x..(x + 2^20)) = 2^20 + 1
====
