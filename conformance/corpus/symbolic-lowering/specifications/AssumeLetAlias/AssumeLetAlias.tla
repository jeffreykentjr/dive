---- MODULE AssumeLetAlias ----
VARIABLE x
A == LET k == TRUE IN k
ASSUME LET k == FALSE IN k
Init == x = TRUE
Next == x' = x
Inv == x = A
====
