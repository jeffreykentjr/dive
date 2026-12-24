---- MODULE SeqMemberViolation ----
EXTENDS Integers, Sequences
(* Membership in Seq(S), which TLC decides without building Seq(S). *)
CONSTANT none
VARIABLES vCount, vQueue, vLast
Ones == Seq({1})
TypeOK == /\ vCount \in 0..2
          /\ vQueue \in {<<>>, <<1>>, <<1, 2>>}
          /\ vLast \in {none, <<1>>, <<1, 2>>}
Init == vCount = 0 /\ vQueue = <<>> /\ vLast = none
Next == /\ vCount < 2
        /\ vCount' = vCount + 1
        /\ vQueue' = Append(vQueue, vCount + 1)
        /\ vLast' = vQueue'
Inv == vQueue \in Ones
====
