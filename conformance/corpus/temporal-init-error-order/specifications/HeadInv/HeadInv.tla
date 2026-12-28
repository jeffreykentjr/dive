---- MODULE HeadInv ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x \in {0, 1}
Next == x' = x
Inv == x # 1
Live == <>(x = 0 => Head(<<>>) = x)
Spec == Init /\ [][Next]_x
====
