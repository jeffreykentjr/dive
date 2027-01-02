---- MODULE Seat ----
\* Two visitors take turns on one seat. A state predicate named under PROPERTY
\* has to hold in the initial states only, so `Empty` holds here although a
\* later state breaks it, and `Served` fails at once although it comes true.
EXTENDS Naturals
CONSTANT Visitors
VARIABLES seat, rides

TypeOK == seat \in Visitors \cup {0} /\ rides \in [Visitors -> 0..2]

Init == seat = 0 /\ rides = [v \in Visitors |-> 0]

Sit(v) == seat = 0 /\ rides[v] < 2 /\ seat' = v /\ rides' = [rides EXCEPT ![v] = @ + 1]
Leave == seat # 0 /\ seat' = 0 /\ UNCHANGED rides

Next == Leave \/ \E v \in Visitors : Sit(v)
Spec == Init /\ [][Next]_<<seat, rides>>

Empty == seat = 0
Fresh == \A v \in Visitors : rides[v] = 0
Served == LET total == rides[1] + rides[2] IN total > 0
====
