---- MODULE RecursiveUndefinedWhole ----
EXTENDS Integers, FiniteSets, Sequences
(* The same body used as a value, which reads every argument. *)
VARIABLES vStep, vOut
\* No value at 2: the division fails there.
f[n \in 0..3] == IF n = 0 THEN 0 ELSE IF n = 2 THEN 1 \div (n - 2) ELSE n + f[0]
TypeOK == vStep \in 0..3 /\ vOut \in 0..3
Init == vStep = f[0] /\ vOut = f[1] - 1
Next == /\ vStep < 3
        /\ vStep # 2
        /\ f[vStep] <= vStep
        /\ vStep' = vStep + 1
        /\ vOut' = f[vStep]
Inv == vStep # 2 => f[vStep] = vStep
Whole == vStep < 1 \/ f # [n \in 0..3 |-> 0]
====
