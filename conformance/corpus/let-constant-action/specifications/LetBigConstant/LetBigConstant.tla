---- MODULE LetBigConstant ----
\* A set too large to enumerate, named only as a value through a `LET`
\* definition, is not computed (issue #2263).
EXTENDS Naturals
VARIABLE x

Big == {f \in [1..9 -> 1..9] : TRUE}
f0 == [i \in 1..9 |-> 1]

Init == x = 0
Step == x < 2 /\ x' = x + 1

Unreached == (x < 0 => (LET s == Big IN s # {})) /\ Step
Member == (LET s == Big IN f0 \in s) /\ Step

InitMember == x = 0 /\ (LET s == Big IN f0 \in s)
====
