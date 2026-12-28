---- MODULE ExtraInit ----
EXTENDS Integers, TLC
(* State predicates beside `Init` in a SPECIFICATION. TLC reads them in the
   order written, and an initial state satisfies all of them. *)
VARIABLES vStep, vMark
vars == <<vStep, vMark>>
TypeOK == vStep \in 0..3 /\ vMark \in 0..3
Init == vStep \in 0..3 /\ vMark = vStep
Next == vStep < 3 /\ vStep' = vStep + 1 /\ vMark' = vMark
Low == vStep < 2
Bound == INSTANCE Limits WITH level <- vStep, Top <- 1
Spec == Init /\ [][Next]_vars

PrintSpec == PrintT(<<"start", 3>>) /\ Spec
AfterSpec == /\ Init
             /\ Low
             /\ [][Next]_vars
LastSpec == /\ Init
            /\ [][Next]_vars
            /\ vStep # 1
            /\ Low
BetweenSpec == /\ vStep \in 0..3
               /\ vStep > 0
               /\ vMark = 3 - vStep
               /\ [][Next]_vars
NestedSpec == 3 > 2 /\ ((Spec /\ Low) /\ WF_vars(Next))
OuterSpec == /\ Spec
             /\ Low
             /\ WF_vars(Next)
InstanceSpec == /\ Init
                /\ Bound!Below
                /\ [][Next]_vars
NoneSpec == /\ Init
            /\ vStep > 7
            /\ [][Next]_vars
FalseSpec == /\ 2 > 3
             /\ Init
             /\ [][Next]_vars
GuardedSpec == /\ Init
               /\ vStep > 1
               /\ 6 \div vStep > 2
               /\ [][Next]_vars

StartedLow == vMark < 2
Climbs == <>(vStep = 3)
====
