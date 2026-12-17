---- MODULE StoredGuard ----
CONSTANT Key
VARIABLE r
TypeInvariant == r \in [tries : [{Key} -> BOOLEAN]]
Init == r = [tries |-> [j \in {Key} |-> TRUE \/ TRUE]]
Next == (r.tries[Key] \/ r.tries[Key]) /\ UNCHANGED r
====
