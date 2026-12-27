---- MODULE InitChoiceViolation ----
EXTENDS Integers, FiniteSets
(* Init chooses variables from sets of functions to records and of functions
   to functions. A later conjunct constrains one, another reads one, and the
   range Val repeats a member. *)
CONSTANTS Proc, Val
VARIABLES vCell, vGrid, vSent, vStep
SmallVal == {1, 1, 2}
Rec == [vote : Val, seen : SUBSET Proc, fwd : [Proc -> {"none", "sent"}]]
TypeOK == /\ vCell \in [Proc -> Rec]
          /\ vGrid \in [1..2 -> [Proc -> 0..1]]
          /\ vSent \in Val
          /\ vStep \in 0..2
Init == /\ vCell \in [Proc -> Rec]
        /\ vGrid \in [1..2 -> [Proc -> 0..1]]
        /\ \A p \in Proc : vCell[p].seen \subseteq {p}
        /\ vGrid[1] = [p \in Proc |-> 0]
        /\ vSent = vCell[1].vote
        /\ vStep = 0
Next == /\ vStep < 2
        /\ vStep' = vStep + 1
        /\ \E p \in Proc :
             /\ vCell' = [vCell EXCEPT ![p].fwd[p] = "sent", ![p].seen = @ \cup {1}]
             /\ vGrid' = [vGrid EXCEPT ![1][p] = 1 - @]
        /\ UNCHANGED vSent
(* False two steps from one choice of Init. *)
Inv == ~ /\ vStep = 2
         /\ vCell[1].vote = 2 /\ vCell[1].fwd[2] = "none"
         /\ vCell[2].vote = 1 /\ vCell[2].seen = {2} /\ vCell[2].fwd[1] = "sent"
         /\ vGrid[2] = [p \in Proc |-> 2 - p]
====
