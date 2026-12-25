---- MODULE LargeSet ----
\* Constants too large to enumerate, named where nothing enumerates them
\* (issue #2272).
EXTENDS Naturals
VARIABLE x

Big == {f \in [1..9 -> 1..9] : TRUE}
Both == Big \cup [1..9 -> 2..9]
f0 == [i \in 1..9 |-> 1]

Init == x = 0
Step == x < 2 /\ x' = x + 1

Unreached == (x < 0 => Big # {}) /\ Step
Member == f0 \in Big /\ Step
Union == f0 \in Both /\ Step

Pair == <<Big, 1>>
Record == [a |-> Big]
InTuple == (x < 0 => Pair # <<{}, 1>>) /\ Step
InRecord == (x < 0 => Record.a # {}) /\ Step
====
