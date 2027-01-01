---- MODULE Count ----
EXTENDS Integers
VARIABLE n
Init == n = 0
Step == n < 2 /\ n' = n + 1
Pick == n' \in {1, 2} /\ n # 2
Safe == Init /\ [][Step]_n
Weak == Safe /\ WF_n(Step)
Strong == Safe /\ SF_n(Step)
Choice == Init /\ [][Pick]_n /\ WF_n(Pick)
Fair == WF_n(Step)
Can == []<>(ENABLED Step)
====
