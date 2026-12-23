---- MODULE RecursiveFunction ----
EXTENDS Naturals
VARIABLE x
count[n \in 0..3] == IF n = 0 THEN 1 ELSE 1 + count[n - 1]
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = count[x]
Inv == x # 2
====
