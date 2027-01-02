---- MODULE Inboxes ----
\* Each node holds the number of copies of every message it has not read. The
\* messages are records of two shapes, and the domain of each inbox changes as
\* messages arrive and are read.
EXTENDS Integers, TLC
CONSTANTS Nodes, Limit
VARIABLES inbox, sent

Messages == {[kind |-> "ping", from |-> n] : n \in Nodes} \cup {[kind |-> "stop"]}

Put(box, m) ==
    IF m \in DOMAIN box THEN [box EXCEPT ![m] = @ + 1] ELSE box @@ (m :> 1)

Drop(box, m) ==
    IF box[m] = 1
    THEN [x \in DOMAIN box \ {m} |-> box[x]]
    ELSE [box EXCEPT ![m] = @ - 1]

Init ==
    /\ inbox = [n \in Nodes |-> <<>>]
    /\ sent = 0

Send(n, m) ==
    /\ sent < Limit
    /\ inbox' = [inbox EXCEPT ![n] = Put(@, m)]
    /\ sent' = sent + 1

Read(n) ==
    /\ \E m \in DOMAIN inbox[n] : inbox' = [inbox EXCEPT ![n] = Drop(@, m)]
    /\ UNCHANGED sent

Next == \E n \in Nodes : Read(n) \/ \E m \in Messages : Send(n, m)

Counted ==
    \A n \in Nodes : \A m \in DOMAIN inbox[n] :
        m \in Messages /\ inbox[n][m] \in 1..sent

Once == \A n \in Nodes : \A m \in DOMAIN inbox[n] : inbox[n][m] < 2
====
