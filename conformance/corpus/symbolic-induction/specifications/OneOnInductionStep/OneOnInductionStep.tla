---- MODULE OneOnInductionStep ----
EXTENDS Naturals
VARIABLES on, busy
TypeInvariant == on \in [1..3 -> BOOLEAN] /\ busy \in BOOLEAN
Init == on = [i \in 1..3 |-> i = 1] /\ busy = FALSE
Start == /\ ~busy
         /\ LET r == CHOOSE i \in 1..3 : on[i]
            IN on' = [i \in 1..3 |-> i = (r % 3) + 1]
         /\ busy' = TRUE
Stop == busy /\ busy' = FALSE /\ on' = on

Next == Start \/ Stop
NotThree == ~on[3]
OneOn == \E i \in 1..3 : on[i]
IndInit == TypeInvariant /\ OneOn
====
