---- MODULE RecursiveOutside ----
EXTENDS Integers, FiniteSets, Sequences
(* An application outside the domain two steps from Init. *)
VARIABLE vStep
f[n \in 0..1] == IF n = 0 THEN 0 ELSE f[n - 1]
TypeOK == vStep \in 0..3
Init == vStep = 0
Next == vStep < 3 /\ vStep' = vStep + 1
Inv == f[vStep] = 0
====
