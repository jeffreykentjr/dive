---- MODULE Cell ----
EXTENDS Naturals
CONSTANTS Limit, Start(_), Raised(_, _)
VARIABLES low, high
Init == Start(low) /\ high = 0
Raise == low < Limit /\ Raised(low, low') /\ UNCHANGED high
Move == low > 0 /\ high < Limit /\ low' = low - 1 /\ high' = high + 1
Next == Raise \/ Move
Spec == Init /\ [][Next]_<<low, high>>
Bounded == low + high <= Limit + Limit
====
