---- MODULE LazyArgument ----
EXTENDS Naturals
(* An operator argument that is partial is read only where the body uses it. *)
VARIABLE x
TypeOK == x \in 0..3
Init == x = 0
At(i) == [j \in 1..3 |-> j][i]
Step(v) == IF x = 0 THEN x' = 1 ELSE x < 3 /\ x' = v + 1
Next == Step(At(x))
Pick(v) == IF x = 0 THEN TRUE ELSE v = x
Pass(w) == Pick(w)
Unused(v) == x \in 0..3
Twice(v) == x = 0 \/ v + v = 2 * x
Inv == Pick(At(x)) /\ Pass(At(x)) /\ Unused(At(x)) /\ Twice(At(x))
====
