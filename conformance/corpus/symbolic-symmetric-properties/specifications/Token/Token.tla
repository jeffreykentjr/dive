---- MODULE Token ----
\* A token moves between interchangeable processes.
EXTENDS TLC, Naturals
CONSTANTS P, First
VARIABLES holder, moves
Init == holder \in P /\ moves = 0
Next == moves < 2 /\ \E p \in P \ {holder} : holder' = p /\ moves' = 1 + moves
Spec == Init /\ [][Next]_<<holder, moves>>
TypeOK == holder \in P /\ moves \in 0..2
Sym == Permutations(P)
\* Hold.
Moves == [][holder' # holder]_holder
Starts == moves = 0 /\ [][moves' > moves]_moves
\* Violated by the second step.
OneMove == [][moves' < 2]_moves
\* Violated by the initial states.
Late == moves = 1 /\ [][TRUE]_moves
\* Violated by a step to First, which SYMMETRY does not preserve.
NeverFirst == [][holder' # First]_holder
====
