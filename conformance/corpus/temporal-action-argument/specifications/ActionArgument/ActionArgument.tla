---- MODULE ActionArgument ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
I == INSTANCE Fair WITH v <- x

Flip == y' = 1 - y /\ x' = x
Step == x' = 1 - x /\ y' = x
Never == x' = 0 /\ x' = 1 /\ y' = y

Init == x = 0 /\ y = 0
Spec == Init /\ [][Step]_vars /\ WF_vars(Step)

Weak(A) == WF_y(A)
PassedStep == Weak(Step)
PassedFlip == Weak(Flip)

HeldFlip == []<>ENABLED ([step |-> Flip].step)
HeldNever == []<>ENABLED ([step |-> Never].step)
HeldFair == WF_y([step |-> Flip].step)
IntoInstance == I!Possible(Never)
====
