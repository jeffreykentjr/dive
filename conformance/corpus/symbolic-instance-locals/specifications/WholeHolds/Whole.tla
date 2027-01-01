---- MODULE Whole ----
EXTENDS Integers
CONSTANTS Top, Sizes
VARIABLE c
Init == c \in {s - 1 : s \in Sizes}
Up(s) == LET next == c + s IN next <= Top /\ c' = next
Next == \E s \in Sizes : Up(s)
Loose == Init /\ [][Next]_c
Spec == Loose /\ \A s \in Sizes : WF_c(Up(s))
Bounded == c \in 0..Top
Fills == <>(c = Top)
Open == ENABLED Next
====
