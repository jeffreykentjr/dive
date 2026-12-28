---- MODULE Settle ----
\* Specifications that assume more of a behavior than WF and SF conjuncts.
EXTENDS Naturals
CONSTANT Fair
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Up == x' = (x + 1) % 3 /\ y' = y
Flip == y' = 1 - y /\ x' = x
Next == Up \/ Flip
Base == Init /\ [][Next]_vars
Settled == Base /\ WF_vars(Up) /\ <>[][Up]_vars
Stopped == Base /\ <>[][Up]_vars
Conditional == Base /\ (Fair => WF_vars(Up))
Weak == Base /\ \A i, j \in 0..1 : (i # j) => WF_vars(Up /\ y = i)
Strong == Base /\ \A i, j \in 0..1 : (i # j) => SF_vars(Up /\ y = i)
Constant == <>[](y = 0) \/ <>[](y = 1)
Returns == []<>(x = 0)
Low == x < 2
====
