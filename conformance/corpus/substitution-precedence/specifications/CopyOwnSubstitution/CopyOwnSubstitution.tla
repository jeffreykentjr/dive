---- MODULE CopyOwnSubstitution ----
EXTENDS Naturals
INSTANCE CopyBase
VARIABLE x
A2 == {2, 3}
Init == x = <<{v \in 0..4 : v \in Nat}, BR>>
Next == x' = x
Inv == x # x
====
