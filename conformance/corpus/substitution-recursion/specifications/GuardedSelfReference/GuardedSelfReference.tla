---- MODULE GuardedSelfReference ----
EXTENDS Naturals
VARIABLE x
Op(n) == n
B(n) == IF n = 0 THEN 2 ELSE Op(n - 1)
Init == x = 0
Next == x < Op(3) /\ x' = x + 1
====
