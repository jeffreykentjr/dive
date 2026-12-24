---- MODULE SeqMember ----
EXTENDS Integers, Sequences
(* Membership in Seq(S), which TLC decides without building Seq(S). *)
CONSTANT none
VARIABLES vCount, vQueue, vLast
Queues == Seq(1..2)
Of(vElems) == Seq(vElems)
Naturals == Nat
Messages == [body : Queues, to : 1..2]
TypeOK == /\ vCount \in 0..2
          /\ vQueue \in {<<>>, <<1>>, <<1, 2>>}
          /\ vLast \in {none, <<1>>, <<1, 2>>}
Init == vCount = 0 /\ vQueue = <<>> /\ vLast = none
Next == /\ vCount < 2
        /\ vCount' = vCount + 1
        /\ vQueue' = Append(vQueue, vCount + 1)
        /\ vLast' = vQueue'
Inv == /\ vQueue \in Seq(1..2)
       /\ vQueue \in Seq(Nat)
       /\ vQueue \in Seq(Int)
       /\ vQueue \in Seq({1}) <=> vCount < 2
       /\ vQueue \notin Seq({}) <=> vCount > 0
       /\ <<vQueue, vQueue>> \in Seq(Seq(1..2))
       /\ [vKey \in {1} |-> vQueue] \in [{1} -> Seq(1..2)]
       /\ <<vCount + 3, "a">> \notin Seq(1..2)
       /\ vLast = none \/ vLast \in Seq(1..2)
       /\ (vLast \in Seq(1..2)) <=> vCount > 0
       /\ vQueue \in Queues
       /\ vQueue \in Of(1..2)
       /\ vCount \in Naturals
       /\ LET vAll == Seq(1..2) IN vQueue \in vAll /\ <<vQueue>> \in Seq(vAll)
       /\ vLast \in Queues \cup {none}
       /\ vLast \in {none} \cup Queues
       /\ (vLast \in Seq({1}) \cup {<<1, 2>>}) <=> vCount > 0
       /\ [body |-> vQueue, to |-> 1] \in Messages
       /\ [body |-> vQueue, to |-> vCount] \notin Messages <=> vCount = 0
====
