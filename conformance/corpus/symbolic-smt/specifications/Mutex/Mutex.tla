---- MODULE Mutex ----
EXTENDS Naturals
CONSTANT Proc
VARIABLES pc, lock
Init == pc = [p \in Proc |-> "idle"] /\ lock = "free"
Try(p) == pc[p] = "idle" /\ pc' = [pc EXCEPT ![p] = "wait"] /\ UNCHANGED lock
Enter(p) == pc[p] = "wait" /\ lock = "free" /\ lock' = p /\ pc' = [pc EXCEPT ![p] = "crit"]
Exit(p) == pc[p] = "crit" /\ lock' = "free" /\ pc' = [pc EXCEPT ![p] = "idle"]
Next == \E p \in Proc : Try(p) \/ Enter(p) \/ Exit(p)
MutualExclusion == \A p, q \in Proc : (pc[p] = "crit" /\ pc[q] = "crit") => p = q
====
