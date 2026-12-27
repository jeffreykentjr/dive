---- MODULE Ticks ----
EXTENDS Integers
\* A step in a temporal formula. Rest is a step of Next that is no Tick.
VARIABLES hr, seen
vars == <<hr, seen>>
Init == hr = 0 /\ seen = FALSE
Tick(n) == hr = n /\ hr' = (hr + 1) % 3 /\ UNCHANGED seen
Rest == seen' = ~seen /\ UNCHANGED hr
Next == (\E n \in 0..2 : Tick(n)) \/ Rest
Fair == Init /\ [][Next]_vars /\ WF_vars(\E n \in 0..2 : Tick(n))
Loose == Init /\ [][Next]_vars /\ WF_vars(Rest)
Always == \A n \in 0..2 : []<><<Tick(n)>>_vars
\* Tick never changes seen.
Never == []<><<Tick(0)>>_seen
====
