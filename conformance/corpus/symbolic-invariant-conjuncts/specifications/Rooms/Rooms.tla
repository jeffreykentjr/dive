---- MODULE Rooms ----
(* A rotation of N seats in each of a few rooms that SYMMETRY permutes. No two
   seats of a room hold the same person. The conjuncts of one room are a large
   decision diagram, and a permutation takes them to those of another room. *)
EXTENDS Integers, TLC

CONSTANTS N, Room, Copies

VARIABLE seat

Seats == 1..N

Symmetry == Permutations(Room)

Init == seat = [r \in Room |-> [s \in Seats |-> s]]

Rotate(r) ==
    /\ seat[r][1] < N
    /\ seat' = [seat EXCEPT ![r] = [s \in Seats |-> seat[r][(s % N) + 1]]]

(* The person in the first seat of room r also takes the second. *)
Copy(r) ==
    /\ Copies
    /\ seat[r][1] = 3
    /\ seat' = [seat EXCEPT ![r][2] = 3]

Next == \E r \in Room : Rotate(r) \/ Copy(r)

Distinct ==
    \A r \in Room : \A i \in Seats : \A j \in Seats :
        i < j => seat[r][i] # seat[r][j]

(* One room is not like the others. *)
Uneven ==
    /\ Distinct
    /\ \A r \in Room : r = (CHOOSE q \in Room : TRUE) => seat[r][1] < N
====
