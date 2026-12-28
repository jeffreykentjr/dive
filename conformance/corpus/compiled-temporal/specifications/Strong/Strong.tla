---- MODULE Strong ----
EXTENDS Integers
VARIABLES x, open
vars == <<x, open>>
TypeInvariant == x \in 0..1 /\ open \in BOOLEAN
Init == x = 0 /\ open = FALSE
Toggle == open' = ~open /\ x' = x
Go == open /\ x = 0 /\ x' = 1 /\ open' = open
Next == Toggle \/ Go
WeakSpec == Init /\ [][Next]_vars /\ WF_vars(Toggle) /\ WF_vars(Go)
StrongSpec == Init /\ [][Next]_vars /\ WF_vars(Toggle) /\ SF_vars(Go)
Passes == <>(x = 1)
====
