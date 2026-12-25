---- MODULE InlineInitLet ----
EXTENDS Integers, Sequences, FiniteSets
VARIABLE x
A == LET k == 7 IN k
Next == x' = x
Spec == (LET k == 1 IN x = k) /\ [][Next]_x
Inv == x = 1
====
