---- MODULE Slot ----
EXTENDS Integers
VARIABLES box, held
Items == {1, 2}
vars == <<box, held>>
Init == box = {} /\ held = {}
Put(S) == box = {} /\ box' = {[kind |-> "put", body |-> S]} /\ UNCHANGED held
Take(m) == held' = m.body /\ box' = {}
\* Removes a message with the set that held has. UNCHANGED tests it.
Skip(m) == held' = m.body /\ UNCHANGED held /\ box' = {}
Next == (\E S \in SUBSET Items : Put(S)) \/ (\E m \in box : Take(m) \/ Skip(m))
Spec == Init /\ [][Next]_vars
\* A step that changes held is one that empties the box.
Emptied == [][box' = {}]_held
Frozen == [][box' = box]_held
====
