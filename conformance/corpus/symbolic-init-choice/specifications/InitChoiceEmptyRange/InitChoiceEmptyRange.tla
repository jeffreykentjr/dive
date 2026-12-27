---- MODULE InitChoiceEmptyRange ----
EXTENDS Integers
(* No function on a nonempty set has an empty range: Init has no state. *)
CONSTANT None
VARIABLES vGrid, vStep
TypeOK == vGrid \in [1..2 -> [1..2 -> 0..1]] /\ vStep \in 0..1
Init == vStep = 0 /\ vGrid \in [1..2 -> [1..2 -> None]]
Next == vStep' = 1 - vStep /\ UNCHANGED vGrid
====
