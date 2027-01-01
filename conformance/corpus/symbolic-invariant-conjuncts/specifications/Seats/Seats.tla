---- MODULE Seats ----
(* Two rooms that SYMMETRY permutes, with an invariant of which one conjunct
   names a room. The renamed conjunct is no other conjunct. Covered and Either
   still keep their meaning under a permutation, since Distinct fails wherever
   that conjunct does. Named does not. *)
EXTENDS Integers, TLC

CONSTANTS N, Room, r1, r2, Copies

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

Covered ==
    /\ Distinct
    /\ seat[r1][1] = 1 => seat[r1][2] # 1

Either ==
    /\ Distinct
    /\ seat[r1][1] # N \/ seat[r2][1] # N \/ seat[r1][2] < N

(* Fails only where room r1 is at its last turn. *)
Named ==
    /\ Distinct
    /\ seat[r1][1] < N
====
