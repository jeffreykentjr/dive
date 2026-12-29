---- MODULE Mapped ----
\* Items wait in a queue before they are counted. The properties name steps of
\* a counter that includes the queue, so their actions assign no variable.
EXTENDS Naturals, Sequences
VARIABLES count, queue
Init == count = 0 /\ queue = <<>>
Put == Len(queue) < 2 /\ queue' = Append(queue, 1) /\ UNCHANGED count
Take == queue # <<>> /\ queue' = Tail(queue) /\ count' = (count + Head(queue)) % 3
Next == Put \/ Take
Spec == Init /\ [][Next]_<<count, queue>> /\ WF_<<count, queue>>(Take)
             /\ SF_<<count, queue>>(Put)
total == (count + Len(queue)) % 3
Up == total' = (total + 1) % 3
Skip == total' = (total + 2) % 3
\* Holds: Put happens again and again.
Counts == []<><<Up>>_total
\* Violated: no step adds two.
Skips == []<><<Skip>>_total
\* Holds: the action has no value while the queue is empty, and is read only on
\* steps that change `taken`, which take an item from it.
taken == count + 0
Drains == []<><<taken' = (taken + Head(queue)) % 3>>_taken
\* An error: the subscript has no value while the queue is empty.
first == Head(queue)
FirstChanges == []<><<first' = 2>>_first
\* Violated: Put never stops.
Stops == ~Counts
====
