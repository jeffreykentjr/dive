---- MODULE SendAck ----
\* The compiled program has 8,681 decision nodes (#2593).
EXTENDS Integers, FiniteSets
VARIABLES x, msgs, acked
vars == <<x, msgs, acked>>
M == 1..4
Two(h) == h \in acked \/ x = 1 \/ h \in msgs
Send == Cardinality(msgs) < 2 /\ (\E m \in M : msgs' = msgs \cup {m}) /\ UNCHANGED <<x, acked>>
Ack == Cardinality(acked) < 2 /\ (\E m \in msgs : acked' = acked \cup {m}) /\ UNCHANGED <<x, msgs>>
Act0 == /\ (\E k \in 1..2 : \A m \in M : Two(m))
        /\ ((x' = x /\ x < 2) \/ x' \in 0..1)
        /\ msgs' = msgs
        /\ acked' = {}
Act1 == /\ (\A m \in msgs : (x < 2 \/ m % 2 = 0))
        /\ x' = x
        /\ msgs' = msgs
        /\ acked' = acked
Init == x = 0 /\ msgs = {} /\ acked = {}
Next == Send \/ Ack \/ Act0 \/ Act1
Spec == Init /\ [][Next]_vars
TypeOK == x \in 0..2 /\ msgs \subseteq M /\ acked \subseteq M
Inv == ~(x = 1 /\ acked = msgs /\ acked # {})
====
