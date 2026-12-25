---- MODULE LetDefInit ----
\* The same in the initial predicate.
EXTENDS Naturals
VARIABLE x
Init == LET A == \E i \in {1, 2} : x = 0 \/ x = i
        IN A
Next == x' = x
====
