---- MODULE Subaction ----
EXTENDS Integers
VARIABLES x, spin
vars == <<x, spin>>
TypeInvariant == x \in 0..2 /\ spin \in BOOLEAN
Init == x = 0 /\ spin = FALSE
Go == x < 2 /\ x' = x + 1 /\ UNCHANGED spin
Spin == spin' = ~spin /\ UNCHANGED x
Next == Go \/ Spin
Whole == Init /\ [][Next]_vars /\ WF_vars(Next)
Part == Init /\ [][Next]_vars /\ WF_x(Go)
Arrives == <>(x = 2)
====
