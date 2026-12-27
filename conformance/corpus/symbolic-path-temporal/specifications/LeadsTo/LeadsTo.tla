---- MODULE LeadsTo ----
EXTENDS Integers
\* Two behaviors leave 1. Weak fairness of the step to 2 decides whether every
\* one of them passes through 2.
VARIABLE x
Init == x = 0
Up == x < 2 /\ x' = x + 1
Reset == x = 2 /\ x' = 0
Idle == x = 1 /\ x' = 1
Next == Up \/ Reset \/ Idle
Spec == Init /\ [][Next]_x /\ WF_x(Up) /\ WF_x(Reset)
Weak == Init /\ [][Next]_x /\ WF_x(Reset)
Answered == (x = 1) ~> (x = 2)
====
