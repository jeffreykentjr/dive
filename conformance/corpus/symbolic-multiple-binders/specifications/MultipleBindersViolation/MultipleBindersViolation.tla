---- MODULE MultipleBindersViolation ----
EXTENDS Integers, FiniteSets
(* Set maps and functions over several bound variables. *)
VARIABLES vCount, vSet, vGrid
P == 1..2
TypeOK == /\ vCount \in 0..2
          /\ vSet \in SUBSET (1..2)
          /\ vGrid \in [P \X P -> 0..4]
Init == vCount = 0 /\ vSet = {} /\ vGrid = [a \in P, b \in P |-> 0]
Next == /\ vCount < 2
        /\ vCount' = vCount + 1
        /\ vSet' = vSet \cup {vCount + 1}
        /\ vGrid' = [a, b \in P |-> IF a \in vSet' /\ b \in vSet' THEN a + b ELSE 0]
Inv == Cardinality({x + y : x, y \in vSet}) < 3
====
