---- MODULE ConstantFunctionBad ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
F[i \in 0..1] == i = 0 \/ i < 1
G == F[y] /\ TRUE
Next == \/ G /\ x' = (x + 1) % 3 /\ y' = y
        \/ x' = x /\ y' = 1 - y
TypeOK == x \in 0..2 /\ y \in 0..1
Small == x < 2
====
