---- MODULE Waiting ----
\* A queue of clients whose waiting part is read through the set of the served.
EXTENDS Integers, Sequences, FiniteSets
VARIABLES queue, served
vars == <<queue, served>>
Client == 1..3
Waiting == LET open(c) == c \notin served IN SelectSeq(queue, open)
Init == queue = <<>> /\ served = {}
Join == \E c \in Client : /\ \A i \in DOMAIN queue : queue[i] # c
                          /\ queue' = Append(queue, c)
                          /\ UNCHANGED served
Serve == Waiting # <<>> /\ served' = served \cup {Head(Waiting)} /\ UNCHANGED queue
Next == Join \/ Serve
Spec == Init /\ [][Next]_vars
Counted == Len(Waiting) = Len(queue) - Cardinality(served)
Suffix == \A i \in 1..Len(Waiting) : Waiting[i] = queue[Cardinality(served) + i]
====
