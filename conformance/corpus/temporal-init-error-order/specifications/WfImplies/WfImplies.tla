---- MODULE WfImplies ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == x' = x + 1
Inv == x # 2
Live == WF_x(Next) => <>(1 \div x = 1)
Spec == Init /\ [][Next]_x
====
