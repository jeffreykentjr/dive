---- MODULE InitChoiceInferred ----
EXTENDS Integers
(* No invariant bounds the variables, so the layout comes from Init, one arm
   of which chooses from a set and the other names one value. *)
VARIABLES vSlot, vCopy, vStep
Slot == [kind : {"a", "b"}, on : [{1, 2} -> BOOLEAN]]
Init == /\ \/ /\ vSlot \in [1..2 -> Slot]
              /\ vCopy = vSlot[1].on[2]
           \/ /\ vSlot = [i \in 1..2 |-> [kind |-> "c", on |-> [j \in {1, 2} |-> FALSE]]]
              /\ vCopy = TRUE
        /\ vStep = IF vSlot[2].kind = "a" THEN 0 ELSE 1
        /\ vSlot[1].kind = "a" \/ vSlot[1].on[1] = vSlot[2].on[1]
Next == /\ vStep < 3
        /\ vStep' = vStep + 1
        /\ \E i \in 1..2 : vSlot' = [vSlot EXCEPT ![i].on[1] = ~@, ![i].kind = "b"]
        /\ UNCHANGED vCopy
Inv == vStep \in 0..3 /\ (vSlot[1].kind = "c" => vCopy)
====
