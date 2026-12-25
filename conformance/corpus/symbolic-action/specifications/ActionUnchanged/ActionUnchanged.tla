---- MODULE ActionUnchanged ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
TypeOK == x \in 0..3 /\ y \in 0..3
Small == x + y < 6
Init == x = 0 /\ y = 0
Next == \/ x < 3 /\ x' = x + 1 /\ UNCHANGED y
        \/ y < 3 /\ y' = y + 1 /\ UNCHANGED x
        \/ UNCHANGED vars
Allowed == ~UNCHANGED vars /\ (x < 2 => UNCHANGED y)
====
