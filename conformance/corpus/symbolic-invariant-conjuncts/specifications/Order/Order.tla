---- MODULE Order ----
(* TLC reads the conjuncts of an invariant from left to right and stops at the
   first that is false. On turn Zero the quotient has no value. Whether that is
   an error depends on what comes before it. All pairs of seats differ on every
   turn, and their conjuncts are too many for one small decision diagram, so
   the guard and the quotient are never in the same one. *)
EXTENDS Integers

CONSTANTS N, Barred, Zero, First, Last

VARIABLES seat, turn

Seats == 1..N

TypeOK == seat \in [Seats -> Seats] /\ turn \in 0..N + 2

Init == seat = [s \in Seats |-> s] /\ turn = 0

Next ==
    /\ turn < N
    /\ turn' = turn + 1
    /\ seat' = [s \in Seats |-> seat[(s % N) + 1]]

(* True in every state of the layout. *)
Always == turn >= 0

Distinct == \A i \in Seats : \A j \in Seats : i < j => seat[i] # seat[j]

Allowed == turn # Barred

Quotient == N \div (turn - Zero) >= -N

Guarded ==
    /\ Allowed
    /\ Distinct
    /\ Quotient

Reversed ==
    /\ Quotient
    /\ Distinct
    /\ Allowed

(* The same two conjuncts, read for the members First and Last. *)
Each ==
    /\ Distinct
    /\ \A k \in 1..4 :
        /\ k = First => Allowed
        /\ k = Last => Quotient

(* The first variable of a pair changes fastest, so TLC reads <<2, 1>> before
   <<1, 2>>. *)
Pairs ==
    /\ Distinct
    /\ \A i, j \in 1..2 :
        /\ i = Last /\ j = First => Allowed
        /\ i = First /\ j = Last => Quotient

(* The order of strings does not follow from their letters. *)
Named ==
    /\ Distinct
    /\ \A k \in {"first", "last"} :
        /\ k = "first" => Allowed
        /\ k = "last" => Quotient
====
