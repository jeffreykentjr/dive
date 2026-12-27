---- MODULE Limited ----
EXTENDS Integers
\* The constraint removes 3 and with it the only way out of the cycle. The
\* step to 3 stays enabled, so fairness of it forbids stopping at 2.
VARIABLE x
Init == x = 0
Up == x < 3 /\ x' = x + 1
Back == x = 2 /\ x' = 0
Spec == Init /\ [][Up \/ Back]_x /\ WF_x(Up \/ Back)
Low == x <= 2
Down == x = 2 => x' # 0
Returns == []<>(x = 0)
Leaves == <>(x = 3)
====
