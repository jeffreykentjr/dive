---- MODULE ViewActionConstrained ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
Next == x' = IF x < 3 THEN x + 1 ELSE 0
Shown == 10 \div (2 - x)
Below == x' < 2
====
