---- MODULE SetToSeqViolation ----
EXTENDS Integers, Sequences, FiniteSets, SequencesExt
(* SetToSeq of a set that depends on the state: its members in value order. *)
VARIABLES vCount, vSet, vQueue
TypeOK == /\ vCount \in 0..3
          /\ vSet \in SUBSET {-1, 0, 2}
          /\ vQueue \in {<<>>, <<2>>, <<-1, 2>>, <<-1, 0, 2>>}
Init == vCount = 0 /\ vSet = {} /\ vQueue = <<>>
Next == /\ vCount < 3
        /\ vCount' = vCount + 1
        /\ vSet' = vSet \cup {IF vCount = 0 THEN 2 ELSE IF vCount = 1 THEN -1 ELSE 0}
        /\ vQueue' = SetToSeq(vSet')
Inv == Len(vQueue) < 2
====
