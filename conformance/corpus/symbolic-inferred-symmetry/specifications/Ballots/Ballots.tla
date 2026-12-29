---- MODULE Ballots ----
\* Each process votes once. Process names index the functions and appear in
\* their values, also inside a sequence for each process.
EXTENDS Integers, Sequences, TLC
CONSTANTS P, none
VARIABLES vote, heard
Init == vote = [p \in P |-> none] /\ heard = [p \in P |-> <<>>]
Vote(p, q) == /\ vote[p] = none
              /\ vote' = [vote EXCEPT ![p] = q]
              /\ heard' = [heard EXCEPT ![q] = Append(@, p)]
Next == \E p, q \in P : Vote(p, q)
Heard == \A p, q \in P : vote[p] = q <=> \E i \in 1..Len(heard[q]) : heard[q][i] = p
Split == \A q \in P : Len(heard[q]) < 3
Sym == Permutations(P)
====
