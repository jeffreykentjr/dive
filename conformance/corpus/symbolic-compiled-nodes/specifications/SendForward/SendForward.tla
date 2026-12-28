---- MODULE SendForward ----
\* As SendAck, with 11,722 nodes and a deadlock.
EXTENDS Integers, FiniteSets
VARIABLES x, msgs, acked
vars == <<x, msgs, acked>>
M == 1..5
Two(h) == h \in acked \/ x = 1 \/ h \in msgs
Send == Cardinality(msgs) < 3 /\ (\E m \in M : msgs' = msgs \cup {m}) /\ UNCHANGED <<x, acked>>
Ack == Cardinality(acked) < 2 /\ (\E m \in msgs : acked' = acked \cup {m}) /\ UNCHANGED <<x, msgs>>
Act0 == /\ x' \in 0..1
        /\ (\A m \in M : Two(m))
        /\ acked' = acked
        /\ msgs' = acked
Init == x = 0 /\ msgs = {} /\ acked = {}
Next == Send \/ Ack \/ Act0
Spec == Init /\ [][Next]_vars
TypeOK == x \in 0..2 /\ msgs \subseteq M /\ acked \subseteq M
Inv == TRUE
====
