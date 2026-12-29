---- MODULE Growing ----
\* The domain 0..n-1 grows. It is empty at first, and the function is then <<>>.
EXTENDS Integers
VARIABLES n, f
Init == n = 0 /\ f = [i \in 0..-1 |-> 0]
Next == n < 2 /\ n' = n + 1 /\ f' = [i \in 0..n |-> 1]
OnlyEmpty == (f = <<>>) <=> (n = 0)
Spec == Init /\ [][Next]_<<n, f>>
====
