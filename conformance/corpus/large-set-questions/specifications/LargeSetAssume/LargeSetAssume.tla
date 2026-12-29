---- MODULE LargeSetAssume ----
\* A set too large to build is not empty (issue #2272). Its first element
\* shows it. TLC builds the set and stops at its limit of 1000000 elements.
EXTENDS Naturals
VARIABLE x

Big == {f \in [1..9 -> 1..9] : f[1] < 9}
ASSUME Big # {}

Init == x = 0
Step == x < 2 /\ x' = x + 1
====
