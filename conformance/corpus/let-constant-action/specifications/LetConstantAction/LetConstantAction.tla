---- MODULE LetConstantAction ----
\* A constant definition used as an action through a `LET` definition: TLC
\* reads its start-up value, so it generates one successor, not one for each
\* disjunct (issue #2263). `Unfolded` is the control, which TLC does split.
EXTENDS Naturals
VARIABLE x

G == TRUE \/ TRUE
E == \E k \in {1, 2} : TRUE
H == LET m == G IN m

Init == x = 0
Step == x < 2 /\ x' = x + 1

Direct == G /\ Step
Named == (LET m == G IN m) /\ Step
Chained == (LET m == G
                n == m
            IN n) /\ Step
Exists == (LET m == E IN m) /\ Step
LetOne == (LET m == 1 IN G) /\ Step
Parameter == (LET m(a) == G IN m(1)) /\ Step
Wrapped == H /\ Step
Unfolded == (LET m == TRUE \/ TRUE IN m) /\ Step

\* An unused `LET` definition that names a variable raises the level of the
\* definition around it, so TLC has no start-up value and splits it.
S == LET d == x IN TRUE \/ TRUE
T == S
F(a) == LET d == x IN TRUE \/ TRUE

Stated == S /\ Step
StatedNamed == (LET m == S IN m) /\ Step
StatedThrough == T /\ Step
StatedParameter == F(1) /\ Step

\* Inside an operator that is only passed, it does not.
P(Op(_)) == Op(1)
U == P(F)
V == P(LAMBDA a : LET d == x IN TRUE \/ TRUE)

Passed == U /\ Step
PassedNamed == (LET m == U IN m) /\ Step
PassedLambda == (LET m == V IN m) /\ Step

---- MODULE Inner ----
VARIABLE y
UG == LET d == y IN TRUE \/ TRUE
====
I == INSTANCE Inner WITH y <- x
Instanced == (LET m == I!UG IN m) /\ Step
====
