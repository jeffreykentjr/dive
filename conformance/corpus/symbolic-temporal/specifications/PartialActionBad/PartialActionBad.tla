---- MODULE PartialActionBad ----
EXTENDS Integers
VARIABLES x, i
Next1 == [j \in 0..1 |-> 1 - j]
TypeOK == x \in 0..1 /\ i \in 0..3
Init == x = 0 /\ i = 0
Flip == i <= 1 /\ x' = Next1[i] /\ i' = 1 - i
Stop == i = 1 /\ x' = x /\ i' = i
Next == Flip \/ Stop
Spec == Init /\ [][Next]_<<x, i>> /\ WF_<<x, i>>(Flip /\ x' = Next1[i])
Settles == []<>(x = 0)
Leaves == <>[](x = 0)
====
