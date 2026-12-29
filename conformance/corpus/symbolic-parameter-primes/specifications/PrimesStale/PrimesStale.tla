---- MODULE PrimesStale ----
\* A prime of a parameter or LET value reads the successor of what it names.
EXTENDS Integers
VARIABLES x, y, z
Changed(a) == a' # a
Later(a) == a'
Through(a) == Later(a + 1)
\* The first reading of `a` is of the current state, the second of the next.
Grows(a) == a >= 0 /\ a' = a + 1
Init == x = 0 /\ y = 0 /\ z = 0
Next == \/ /\ x' = (x + 1) % 4
           /\ y' = Through(x) % 4
           /\ z' = IF Changed(x) THEN LET v == x * 2 IN v' - v ELSE 9
        \/ /\ x < 3
           /\ x' = x + 1
           /\ Grows(x)
           /\ y' = y
           /\ z' = IF ENABLED (x' = 0 /\ Later(x) = 0) THEN 5 ELSE 6
Spec == Init /\ [][Next]_<<x, y, z>>
\* Violated: `Through(x)` is the new `x` plus one.
Old == x = 1 /\ z = 2 => y # 2
====
