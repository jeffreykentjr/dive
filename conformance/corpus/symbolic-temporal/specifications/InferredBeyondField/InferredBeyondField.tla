---- MODULE InferredBeyondField ----
EXTENDS Integers
VARIABLE x
Proc == {1, 2}
Init == x = [i \in Proc |-> "b"]
Up(p) == x[p] = "b" /\ x' = [x EXCEPT ![p] = "c"]
Next == x[1] = "a" /\ Up(2)
Spec == Init /\ [][Next]_x
Prop == WF_x(Up(1))
====
