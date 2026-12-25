---- MODULE PassedInFunction ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
F(a) == LET d == y IN TRUE \/ TRUE
P(Op(_)) == Op(1)
f == [i \in {1} |-> P(F)]
G == f[1]
Next == G /\ x < 2 /\ x' = x + 1 /\ y' = 0
TypeOK == x \in 0..2 /\ y \in 0..1
====
