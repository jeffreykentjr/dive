---- MODULE ZeroBasedViolated ----
\* The guard that compares a function on 0..1 with the empty sequence is
\* never true, so f takes its second value.
EXTENDS Integers
VARIABLE f
Init == f = [i \in 0..1 |-> 0]
Next == f' = IF f = <<>> THEN f ELSE [i \in 0..1 |-> 1]
Zero == f[0] = 0
Spec == Init /\ [][Next]_f
====
