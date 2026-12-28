---- MODULE RecursiveCounts ----
EXTENDS Integers
(* One guard for each value of vShape. TLC walks the body of the function at
   its argument, so each arm that holds is a successor of its own; under a
   negation, and for the members of a quantifier's set, it is a value. *)
VARIABLES vShape, vStep
open[n \in 0..3] == n = 0 \/ vStep < 2 \/ (n > 0 /\ open[n - 1])
fixed[n \in 0..3] == (n = 0 \/ n < 2) \/ (n > 0 /\ fixed[n - 1])
some[n \in 0..3] == n = 0 \/ ((\E k \in 1..2 : k <= n) /\ n > 0 /\ some[n - 1])
grow[n \in 0..3] == IF n = 0 THEN {0} ELSE grow[n - 1] \cup {n % 2, vStep % 3}
At(h, n) == h[n]
Local(n) == LET h[k \in 0..3] == k = 0 \/ (k > 0 /\ h[k - 1]) \/ vStep = k IN h[n]
Guard == \/ vShape = 0 /\ open[vStep]
         \/ vShape = 1 /\ fixed[vStep]
         \/ vShape = 2 /\ some[vStep]
         \/ vShape = 3 /\ ~(~open[vStep])
         \/ vShape = 4 /\ Local(vStep)
         \/ vShape = 5 /\ At(open, vStep)
         \/ vShape = 6 /\ \E e \in grow[vStep] : e <= vStep
         \/ vShape = 7 /\ \A e \in grow[vStep] : e \in 0..2
TypeOK == vShape \in 0..7 /\ vStep \in 0..3
Init == vShape \in 0..7 /\ vStep = 0 /\ (vShape > 1 \/ fixed[2 + vShape])
Next == Guard /\ vStep < 3 /\ vStep' = vStep + 1 /\ UNCHANGED vShape
====
