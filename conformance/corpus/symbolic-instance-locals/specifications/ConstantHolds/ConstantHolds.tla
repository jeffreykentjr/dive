---- MODULE ConstantHolds ----
EXTENDS Integers
VARIABLE c
W == INSTANCE Whole WITH Top <- 1 + 3, Sizes <- {s \in 1..3 : s # 3}
Spec == W!Spec
Claim == W!Open <=> c < 4
====
