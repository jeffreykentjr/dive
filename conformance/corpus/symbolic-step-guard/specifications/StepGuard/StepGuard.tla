---- MODULE StepGuard ----
\* A step property reads the field of a request that Send puts in the queue.
\* Where Send is not enabled, the buffer may hold no record.
EXTENDS Naturals, Sequences
CONSTANT None
VARIABLES buf, queue
Requests == [op : {"read", "write"}, id : 0..1]
Init == buf = None /\ queue = <<>>
Fill == buf = None /\ \E r \in Requests : buf' = r /\ UNCHANGED queue
Send == buf # None /\ queue = <<>> /\ queue' = Append(queue, buf) /\ buf' = None
Take == queue # <<>> /\ queue' = Tail(queue) /\ UNCHANGED buf
Next == Fill \/ Send \/ Take
Spec == Init /\ [][Next]_<<buf, queue>>
Sent == IF queue = <<>> THEN None ELSE Head(queue).op
\* Holds.
Prop == [][Sent = None \/ Sent' = None]_Sent
====
