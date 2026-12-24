---- MODULE FoldOpsViolation ----
EXTENDS Integers, Sequences, FiniteSets, FiniteSetsExt, Functions, SequencesExt
(* The mutant: the invariant fails in the third state. *)
CONSTANTS n1, n2
VARIABLES vCount, vSet, vFun, vQueue
Nodes == {n1, n2}
Add(vElem, vAcc) == vAcc * 10 + vElem
TypeOK == /\ vCount \in 0..2
          /\ vSet \in SUBSET (1..2)
          /\ vFun \in [Nodes -> 0..2]
          /\ vQueue \in {<<>>, <<1>>, <<1, 2>>}
Init == vCount = 0 /\ vSet = {} /\ vFun = [vNode \in Nodes |-> 0] /\ vQueue = <<>>
Next == /\ vCount < 2
        /\ vCount' = vCount + 1
        /\ vSet' = vSet \cup {vCount + 1}
        /\ vFun' = [vFun EXCEPT ![n1] = vCount + 1]
        /\ vQueue' = Append(vQueue, vCount + 1)
Inv == SumSet(vSet) < 3
====
