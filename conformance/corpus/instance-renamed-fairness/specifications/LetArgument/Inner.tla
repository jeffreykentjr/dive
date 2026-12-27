---- MODULE Inner ----
EXTENDS Naturals
VARIABLES x, y
Can(A, s) == ENABLED <<s' = 1 - s /\ A>>_<<x, y>>
Through(A, s) == Can(A, s)
Action == LET same == UNCHANGED x IN Can(same, x)
State == LET s == x IN Can(UNCHANGED x, s)
Both == LET same == UNCHANGED x
            s == x
        IN Can(same, s)
Nested == LET s == x IN LET same == UNCHANGED s IN Through(same, s)
Direct == Can(UNCHANGED x, x)
====
