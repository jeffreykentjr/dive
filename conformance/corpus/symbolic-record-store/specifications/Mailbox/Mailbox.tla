---- MODULE Mailbox ----
EXTENDS Integers
CONSTANTS a, b, Nothing
VARIABLES asked, wanted, network
Clients == {a, b}
Items == {1, 2}
vars == <<asked, wanted, network>>
Init == /\ asked = [c \in Clients |-> {}]
        /\ wanted = [c \in Clients |-> {}]
        /\ network = {}
Ask(c, S) == /\ asked[c] = {} /\ S # {}
             /\ asked' = [asked EXCEPT ![c] = S]
             /\ network' = network \cup {[type |-> "ask", from |-> c, body |-> S]}
             /\ UNCHANGED wanted
\* A "ping" message has no body. No step of Next reads it as a set.
Ping(c) == /\ asked[c] # {}
           /\ network' = network \cup {[type |-> "ping", from |-> c, body |-> Nothing]}
           /\ UNCHANGED <<asked, wanted>>
Take(m) == /\ m \in network /\ m.type = "ask"
           /\ wanted' = [wanted EXCEPT ![m.from] = m.body]
           /\ network' = network \ {m}
           /\ UNCHANGED asked
Next == \/ \E c \in Clients : Ping(c) \/ \E S \in SUBSET Items : Ask(c, S)
        \/ \E m \in network : Take(m)
\* Takes every message, so it stores the body of a ping too.
NextAny == \/ \E c \in Clients : Ping(c) \/ \E S \in SUBSET Items : Ask(c, S)
           \/ \E m \in network : /\ wanted' = [wanted EXCEPT ![m.from] = m.body]
                                 /\ network' = network \ {m}
                                 /\ UNCHANGED asked
Spec == Init /\ [][Next]_vars
Asks == [type : {"ask"}, from : Clients, body : SUBSET Items]
NextAsk == \/ \E c \in Clients, S \in SUBSET Items : Ask(c, S)
           \/ \E m \in network : Take(m)
Unfair == Init /\ [][NextAsk]_vars
Fair == Unfair /\ \A m \in Asks : WF_vars(Take(m))
SpecAny == Init /\ [][NextAny]_vars
Received == \A c \in Clients : wanted[c] \in {{}, asked[c]}
NeverBoth == ~\E c \in Clients : wanted[c] = Items
Arrives == \A c \in Clients : asked[c] # {} ~> wanted[c] = asked[c]
====
