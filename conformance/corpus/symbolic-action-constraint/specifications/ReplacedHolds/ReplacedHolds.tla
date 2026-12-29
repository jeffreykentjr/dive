---- MODULE ReplacedHolds ----
EXTENDS Integers
CONSTANTS Limit, Steps
VARIABLES n, m
vars == <<n, m>>
Three == 3
Ones == {1, 2}
Init == n = 0 /\ m = 0
Zero == n = 0 /\ m \in 0..1
TypeOK == n \in 0..5 /\ m \in 0..1
Inc == \E d \in Steps : n + d <= 5 /\ n' = n + d /\ UNCHANGED m
Flip == m' = 1 - m /\ UNCHANGED n
Next == Inc \/ Flip
Spec == Init /\ [][Next]_vars /\ WF_vars(Inc)
Bounded == n' <= Limit
Quiet == m' = 0
Even == n' # 3
Never == n' > 5
Below == n <= 4
Small == n <= 3
Low == n < 5
Reaches == <>(n = 3)
Rises == [][n' >= n]_vars
Skips == [][n' # n + 2]_vars
Back == []<>(m = 0)
Next2 == n < 3 /\ n' = n + 1 /\ UNCHANGED m
====
