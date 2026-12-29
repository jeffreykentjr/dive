---- MODULE Slots ----
\* Interchangeable processes that each take a slot once.
EXTENDS TLC, Naturals
CONSTANTS P, First
VARIABLE taken
Init == taken = [p \in P |-> 0]
Next == \E p \in P : taken[p] = 0 /\ taken' = [taken EXCEPT ![p] = 1]
Spec == Init /\ [][Next]_taken
TypeOK == taken \in [P -> 0..1]
Sym == Permutations(P)
\* Holds.
Keeps == Init /\ [][\A p \in P : taken'[p] >= taken[p]]_taken
\* Violated by the last step.
NotAll == [][\E p \in P : taken'[p] = 0]_taken
\* Violated when First is the last to take its slot. SYMMETRY hides that
\* step from TLC.
NotLast == [][taken[First] = 0 /\ taken'[First] = 1
              => \E p \in P : taken'[p] = 0]_taken
====
