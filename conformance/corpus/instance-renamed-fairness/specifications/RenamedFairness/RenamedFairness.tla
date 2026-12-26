---- MODULE RenamedFairness ----
EXTENDS Naturals
VARIABLES x, y
A == INSTANCE Abs WITH v <- x
P == INSTANCE Abs WITH v <- <<x, y>>
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next == UNCHANGED vars
Safety == Init /\ [][Next]_vars
SpecWeak == Safety /\ A!WeakZero
SpecStrong == Safety /\ A!StrongZero
SpecPair == Safety /\ P!WeakPair
Reaches == <>(x = 1)
FairZero == A!WeakZero /\ A!StrongZero /\ P!WeakPair
FairOne == A!WeakOne
====
