---- MODULE RecursiveOperator ----
EXTENDS Naturals
VARIABLE x
RECURSIVE Count(_)
Count(n) == IF n = 0 THEN 1 ELSE 1 + Count(n - 1)
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = Count(x)
Inv == x # 2
====
