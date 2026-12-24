---- MODULE MultipleBinders ----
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
Inv == /\ {x + y : x \in vSet, y \in P} = (IF vCount = 0 THEN {} ELSE IF vCount = 1 THEN 2..3 ELSE 2..4)
       /\ {x + y : x, y \in vSet} = (IF vCount = 0 THEN {} ELSE IF vCount = 1 THEN {2} ELSE 2..4)
       /\ Cardinality({<<x, y>> : x \in vSet, y \in vSet}) = vCount * vCount
       /\ vCount = 2 => vGrid[1, 2] = 3 /\ vGrid[<<2, 2>>] = 4
       /\ DOMAIN vGrid = P \X P
====
