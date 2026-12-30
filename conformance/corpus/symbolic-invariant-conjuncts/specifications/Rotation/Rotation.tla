---- MODULE Rotation ----
(* No two of the N seats hold the same person. For each pair of seats that is
   a decision diagram of a few hundred nodes. One diagram for all pairs has
   more than 2^20: after the first half of the seats it has to know which
   people it has seen. *)
EXTENDS Integers

CONSTANTS N, Copies

VARIABLES seat, turn

Seats == 1..N

TypeOK == seat \in [Seats -> Seats] /\ turn \in 0..N

Init == seat = [s \in Seats |-> s] /\ turn = 0

Rotate ==
    /\ turn < N
    /\ turn' = turn + 1
    /\ seat' = [s \in Seats |-> seat[(s % N) + 1]]

(* The person in seat a also takes seat a + 1. *)
Copy ==
    /\ turn = 2
    /\ \E a \in Copies : seat' = [seat EXCEPT ![a + 1] = seat[a]]
    /\ UNCHANGED turn

Next == Rotate \/ Copy

Differ(i, j) == seat[i] # seat[j]

Distinct ==
    /\ turn = N => seat[1] = 1
    /\ \A i \in Seats : \A j \in Seats : i < j => Differ(i, j)

(* Seat 1 holds 4 on turn 3. *)
Returned ==
    /\ \A i \in Seats : \A j \in Seats : i < j => Differ(i, j)
    /\ turn = 3 => seat[1] = 1

(* The quotient has no value on turn 0. The first conjunct protects it, and
   fails there. *)
Started == turn # 0 /\ N \div turn >= 1
Shared == turn <= N /\ (turn # 0 => N \div turn >= 1)
====
