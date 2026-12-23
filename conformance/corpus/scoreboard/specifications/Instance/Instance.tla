---- MODULE Instance ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE InstanceBase WITH K <- 1, y <- x
TypeInvariant == x \in 0..3
Init == x = 0
Next == x < 3 /\ x' = I!Inc
Inv == x # 2
====
