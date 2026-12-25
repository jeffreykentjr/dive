---- MODULE InlineNextLet ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
A == LET k == 7 IN k
Spec == x = 0 /\ [][LET k == 1 IN x < 2 /\ x' = x + k]_x
Inv == x < 2
====
