---- MODULE NamedConstant ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
H == \E v \in 0..2 : ~v = 2
G == LET d == y IN H
Next == G /\ x' = (x + 1) % 3 /\ y' = y
TypeOK == x \in 0..2 /\ y \in 0..2
====
