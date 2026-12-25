---- MODULE InstanceEnabled ----
EXTENDS Naturals
CONSTANT K
VARIABLE x
I == INSTANCE InstanceEnabledBase WITH y <- x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = IF ENABLED I!Move THEN x + 1 ELSE 0
Inv == x # 2
====
