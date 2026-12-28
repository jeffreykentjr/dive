---- MODULE RecursiveReplaced ----
EXTENDS Integers, FiniteSets, Sequences
(* The configuration replaces an operator and a constant the bodies read,
   and one recursive function by another. *)
CONSTANTS Base, Table
VARIABLE vStep
---- MODULE Inner ----
CONSTANT Given
climb[n \in 0..4] == IF n = 0 THEN Given ELSE climb[n - 1] + 1
====
Now == INSTANCE Inner WITH Given <- vStep
Once == INSTANCE Inner WITH Given <- 1
Step == 2
One == 1
Start == 0
\* Named by the configuration in place of Base, Step, Table and slow.
chain[n \in 0..4] == IF n <= Base THEN Base ELSE chain[n - Step] + 1
slow[n \in 0..4] == IF n = 0 THEN 9 ELSE slow[n - 1]
fast[n \in 0..4] == IF n = 0 THEN 1 ELSE fast[n - 1]
table[n \in 0..4] == IF n = 0 THEN FALSE ELSE n = 3 \/ ~table[n - 1]
TypeOK == vStep \in 0..4
Init == vStep = chain[1] - 1
Next == /\ vStep < 4
        /\ \/ Table[vStep] /\ vStep' = vStep + slow[vStep]
           \/ ~Table[vStep] /\ vStep' = chain[vStep] + 1
Inv == /\ slow[vStep] = 1 /\ chain[vStep] <= vStep + 1
       /\ Now!climb[2] = vStep + 2 /\ Once!climb[2] = 3
====
