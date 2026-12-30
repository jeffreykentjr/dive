---- MODULE Channel ----
EXTENDS Integers, Sequences
CONSTANTS a, b, Nothing
VARIABLES channel, held
Clients == {a, b}
Items == {1, 2}
vars == <<channel, held>>
Init == channel = <<>> /\ held = [c \in Clients |-> {}]
Send(c, S) == /\ channel = <<>>
              /\ channel' = Append(channel, [to |-> c, body |-> S])
              /\ UNCHANGED held
\* The receiver and the set both come from the message, so the step replaces
\* one of two sets by one of four.
Store == /\ held' = [held EXCEPT ![Head(channel).to] = Head(channel).body]
         /\ channel' = Tail(channel)
Deliver == channel # <<>> /\ Head(channel).body # Nothing /\ Store
Drop == /\ channel # <<>> /\ Head(channel).body = Nothing
        /\ channel' = Tail(channel) /\ UNCHANGED held
Sends == \E c \in Clients, S \in (SUBSET Items) \cup {Nothing} : Send(c, S)
Next == Sends \/ Deliver \/ Drop
\* Stores what the message holds, also when that is no set.
NextAny == Sends \/ (channel # <<>> /\ Store)
Stored == \A c \in Clients : held[c] \subseteq Items
NeverBoth == \A c \in Clients : held[c] # Items
OnlySets == \A c \in Clients : held[c] # Nothing
====
