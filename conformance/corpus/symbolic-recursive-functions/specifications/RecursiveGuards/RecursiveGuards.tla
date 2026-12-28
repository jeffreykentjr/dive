---- MODULE RecursiveGuards ----
EXTENDS Integers, FiniteSets, Sequences
(* A recursive function in action position is walked, so each arm of its
   body that holds gives a successor. Another bounds a quantifier. *)
VARIABLES vStep, vMark
reach[n \in 0..3] == \/ n = 0
                     \/ vMark # n
                     \/ (n > 0 /\ reach[n - 1])
down[n \in 0..3] == IF n = 0 THEN {0} ELSE {n} \cup down[n - 1]
both[n \in 0..3] == (n = 0 \/ n = 1) \/ (n > 0 /\ both[n - 1])
TypeOK == vStep \in 0..3 /\ vMark \in 0..3
Init == /\ vStep = 0
        /\ vMark \in 0..1
        /\ LET start[n \in 0..2] == n = 0 \/ vMark = n - 1 \/ (n > 0 /\ start[n - 1])
           IN  start[2]
Next == \/ /\ vStep < 3
           /\ reach[vStep]
           /\ vStep' = vStep + 1
           /\ \E n \in down[vStep] : vMark' = n
        \/ /\ vStep = 3
           /\ both[vMark]
           /\ \E n \in down[vMark] : vMark' = n
           /\ vStep' = 0
Inv == vMark \in down[3]
====
