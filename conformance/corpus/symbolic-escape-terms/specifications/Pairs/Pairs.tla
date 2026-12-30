---- MODULE Pairs ----
(* Bump steps to a value of c that Init does not hold, from the states where
   left[p][k] and right[p][Opposite(k)] are both TRUE for some p and k. That
   set is a union of 21 small sets, but one decision diagram for all of it
   has more than 2^21 nodes: halfway through the indices it has to know 21
   flags. The flags past Pairs make the state too wide for the layout that
   takes in every value at once. *)
EXTENDS Integers, TLC

CONSTANTS P, K, Pairs, Meet

VARIABLES left, right, c

vars == <<left, right, c>>

Opposite(k) == Pairs + 2 - k

None == [p \in P |-> [k \in 1..K |-> FALSE]]

Init == left = None /\ right = None /\ c = 0

Left(p, k) ==
    /\ left = None
    /\ right = None \/ k = Meet
    /\ left' = [left EXCEPT ![p][k] = TRUE]
    /\ UNCHANGED <<right, c>>

Right(p, k) ==
    /\ right = None
    /\ left = None \/ k = Opposite(Meet)
    /\ right' = [right EXCEPT ![p][k] = TRUE]
    /\ UNCHANGED <<left, c>>

Bump(p, k) ==
    /\ k <= Pairs
    /\ c < 1
    /\ left[p][k] /\ right[p][Opposite(k)]
    /\ c' = c + 1
    /\ left' = [left EXCEPT ![p][k] = FALSE]
    /\ UNCHANGED right

Next == \E p \in P, k \in 1..K : Left(p, k) \/ Right(p, k) \/ Bump(p, k)

Few == c <= 1
Never == c = 0

Sym == Permutations(P)
====
