---- MODULE FoldOps ----
EXTENDS Integers, Sequences, FiniteSets, FiniteSetsExt, Functions, SequencesExt
(* Folds and Quantify over values that depend on the state. *)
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
Inv == /\ SumSet(vSet) = (IF vCount = 0 THEN 0 ELSE IF vCount = 1 THEN 1 ELSE 3)
       /\ ProductSet(vSet) = (IF vCount = 2 THEN 2 ELSE 1)
       /\ FoldSet(Add, 0, vSet) = (IF vCount = 0 THEN 0 ELSE IF vCount = 1 THEN 1 ELSE 12)
       /\ FoldFunction(+, 0, vFun) = vCount
       /\ FoldFunctionOnSet(LAMBDA vElem, vAcc : vAcc + vElem, 0, vFun, Nodes) = vCount
       /\ FoldFunctionOnSet(+, 0, vFun, {n2}) = 0
       /\ FoldLeft(LAMBDA vAcc, vElem : vAcc * 10 + vElem, 0, vQueue) = FoldSet(Add, 0, vSet)
       /\ FoldRight(Add, vQueue, 0) = (IF vCount = 0 THEN 0 ELSE IF vCount = 1 THEN 1 ELSE 21)
       /\ FoldSeq(+, 0, vQueue) = SumSet(vSet)
       /\ FoldFunctionOnSet(+, 0, <<4, 5, 6>>, {1, 3}) = 10
       /\ FoldFunctionOnSet(+, 0, vQueue, DOMAIN vQueue) = SumSet(vSet)
       /\ FoldFunctionOnSet(+, 0, vQueue, vSet) = SumSet(vSet)
       /\ Quantify(Nodes, LAMBDA vNode : vFun[vNode] = 0) = (IF vCount = 0 THEN 2 ELSE 1)
====
