---- MODULE ImpliedInitOverride ----
\* The property's initial predicate fails on the initial state x = 1, which
\* the overridden Init admits. TLC's -simulate never checks it (D-036).
EXTENDS Naturals
VARIABLE x
I == INSTANCE ImpliedInitInner
Init == x = 0
MyInit == x \in {0, 1}
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == I!Spec
====
