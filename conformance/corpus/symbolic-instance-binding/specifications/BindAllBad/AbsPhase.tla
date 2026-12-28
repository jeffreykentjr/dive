---- MODULE AbsPhase ----
CONSTANT Procs
VARIABLES phase, ready
vars == <<phase, ready>>
AInit == phase = [p \in Procs |-> "idle"] /\ ready = {}
Enter(p) == /\ phase[p] = "idle"
            /\ phase' = [phase EXCEPT ![p] = "busy"]
            /\ ready' = ready
Mark(p) == /\ phase[p] = "busy"
           /\ ready' = ready \cup {p}
           /\ phase' = phase
Leave(p) == /\ p \in ready
            /\ phase' = [phase EXCEPT ![p] = "idle"]
            /\ ready' = ready \ {p}
ANext == \E p \in Procs : Enter(p) \/ Mark(p) \/ Leave(p)
ASpec == AInit /\ [][ANext]_vars
Rests == \A p \in Procs : []<>(phase[p] = "idle")
AAll == ASpec /\ Rests
====
