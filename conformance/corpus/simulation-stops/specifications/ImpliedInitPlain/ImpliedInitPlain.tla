---- MODULE ImpliedInitPlain ----
\* As ImpliedInitOverride, with the wider Init written directly (D-036).
EXTENDS Naturals
VARIABLE x
I == INSTANCE ImpliedInitInner
Init == x \in {0, 1}
Next == UNCHANGED x
Spec == Init /\ [][Next]_x
Prop == I!Spec
====
