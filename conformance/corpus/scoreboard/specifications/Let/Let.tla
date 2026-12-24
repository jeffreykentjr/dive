---- MODULE Let ----
EXTENDS Naturals
VARIABLE x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = LET y == x + 1 IN IF y > 0 THEN y ELSE 0
Inv == x # 2
====
