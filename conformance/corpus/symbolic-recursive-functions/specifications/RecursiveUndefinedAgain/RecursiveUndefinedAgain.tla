---- MODULE RecursiveUndefinedAgain ----
EXTENDS Integers
(* Two names for one application that has no value in the last state. TLC
   reads only the second, which no missing value may pass for a match. *)
VARIABLE vStep
TypeOK == vStep \in 0..3
Init == vStep = 2
Next == vStep > 0 /\ vStep' = vStep - 1
Inv == LET f[n \in 0..3] == IF n = 0 THEN 1 \div n ELSE IF n = 1 THEN 0 ELSE f[n - 1]
           unread == f[vStep]
           again == f[vStep]
       IN  again # 5
====
