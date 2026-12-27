---- MODULE InitChoiceLarge ----
EXTENDS Integers
(* 262,144 initial states from one choice. *)
VARIABLES vCell, vStep
Rec == [vote : 0..3, fwd : [{1, 2} -> 0..3]]
TypeOK == vCell \in [1..3 -> Rec] /\ vStep \in 0..1
Init == vCell \in [1..3 -> Rec] /\ vStep = 0
Next == /\ vStep = 0
        /\ vStep' = 1
        /\ vCell' = [vCell EXCEPT ![1].vote = 0, ![2].fwd[1] = 3]
====
